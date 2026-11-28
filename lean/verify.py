#!/usr/bin/env python3
"""Rebuild every proof module and audit the actual elaborated theorem environment."""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / "logs"
LOGS.mkdir(exist_ok=True)
MAIN_ENTRY = "Research.HFFullCounterexample.exists_full_coulomb_counterexample"


def without_lean_comments(text: str) -> str:
    """Keep declaration scanning out of line and nested block comments."""
    out: list[str] = []
    i, depth = 0, 0
    in_string = False
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < len(text):
                out.append(text[i + 1])
                i += 2
            else:
                if text[i] == '"':
                    in_string = False
                i += 1
        elif pair == "/-":
            out.append(" ")
            depth = 1
            i += 2
        elif pair == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            in_string = text[i] == '"'
            i += 1
    if depth:
        raise RuntimeError("Unclosed Lean block comment")
    return "".join(out)


def run(args: list[str], log: str) -> str:
    print("RUN " + " ".join(args), flush=True)
    start = time.monotonic()
    with (LOGS / log).open("w", encoding="utf-8") as stream:
        stream.write("$ " + " ".join(args) + "\n")
        stream.flush()
        result = subprocess.run(args, cwd=ROOT, text=True, stdout=stream, stderr=subprocess.STDOUT)
        stream.write(f"\nEXIT_CODE={result.returncode}\nELAPSED_SECONDS={time.monotonic()-start}\n")
    output = (LOGS / log).read_text(encoding="utf-8")
    if result.returncode:
        raise RuntimeError(f"{args!r} failed; see logs/{log}")
    # A recovered elaborator panic can still accompany exit status zero.
    # Such a run is not accepted as a clean verification result.
    diagnostic = re.search(
        r"^(?:PANIC\b|uncaught exception\b|(?:error|warning):|"
        r".*?:\d+:\d+:\s*(?:error|warning)\b)",
        output, re.M | re.I,
    )
    if diagnostic:
        raise RuntimeError(f"Lean diagnostic in successful process; see logs/{log}")
    return output.split("\n", 1)[1].rsplit("\nEXIT_CODE=", 1)[0]


# Public declarations are extracted with a namespace/section stack, then checked
# against the elaborated environment. The environment also supplies private and
# generated theorems from every project module, including proof helpers.
def declared_theorems(code: str) -> list[str]:
    stack: list[tuple[str, str]] = []
    result: list[str] = []
    for line in code.splitlines():
        m = re.match(r"^(?:noncomputable\s+)?(namespace|section)(?:\s+([^\s]+))?\s*$", line)
        if m:
            stack.append((m.group(1), m.group(2) or ""))
            continue
        m = re.match(r"^end(?:\s+([^\s]+))?\s*$", line)
        if m:
            if not stack:
                raise RuntimeError(f"Unmatched namespace/section end: {line}")
            kind, label = stack.pop()
            if m.group(1) and m.group(1) != label:
                raise RuntimeError(f"Namespace/section end mismatch: {line}, {kind} {label}")
            continue
        m = re.match(r"^(?:(protected|private)\s+)?(?:theorem|lemma)\s+([^\s(:]+)", line)
        if m and m.group(1) != "private":
            prefix = ".".join(label for kind, label in stack if kind == "namespace")
            name = m.group(2)
            if name.startswith("_root_."):
                name = name[len("_root_."):]
            elif prefix:
                name = prefix + "." + name
            result.append(name)
    return result

explicit_theorems: list[str] = []
sources: list[dict[str, str]] = []
for source in sorted((ROOT / "Research").glob("*.lean")):
    content = source.read_text(encoding="utf-8")
    banned = re.findall(
        r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b|skipKernelTC|implemented_by", content,
    )
    if banned:
        raise RuntimeError(f"Forbidden proof escape in {source.name}: {banned}")
    explicit_theorems.extend(declared_theorems(without_lean_comments(content)))
    sources.append({
        "file": str(source.relative_to(ROOT)),
        "sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    })

driver_sources = [{"file": name, "sha256": hashlib.sha256((ROOT / name).read_bytes()).hexdigest()}
                  for name in ["Research.lean", "TheoremInventory.lean", "BatchAxiomAudit.lean",
                               "StatementAudit.lean", "verify.py", "lakefile.toml", "lake-manifest.json",
                               "lean-toolchain"]]
version = run(["lake", "env", "lean", "--version"], "lean_version.log").strip()
build = run(["lake", "--wfail", "--rehash", "build"], "lake_build.log")
rebuilt_modules = [item["file"][:-5].replace("/", ".") for item in sources
                   if re.search(r"\bBuilt " + re.escape(item["file"][:-5].replace("/", ".")) + r"(?:\s|$)", build)]
inventory_output = run(["lake", "env", "lean", "TheoremInventory.lean"], "theorem_inventory.log")
inventory = sorted(set(re.findall(r"THEOREM\|([^\s|]+)\|([^\s|]+)", inventory_output)))
if not inventory:
    raise RuntimeError("The elaborated theorem inventory is empty")
theorems = sorted({name for module, name in inventory})
missing = set(explicit_theorems) - set(theorems)
if missing:
    raise RuntimeError(f"Declared theorems missing from actual joint import: {sorted(missing)}")
if MAIN_ENTRY not in theorems:
    raise RuntimeError("The unconditional original counterexample theorem is missing")
for source in sources:
    module = source["file"][:-5].replace("/", ".")
    if not any(m == module for m, _ in inventory):
        raise RuntimeError(f"Module missing from joint theorem inventory: {module}")

# Reuse the official collector behind #print axioms with a shared visited set.
# Auditing the union is logically sufficient for the allowed-axiom gate and
# additionally covers all project definitions and generated declarations.
# Repeating the full Mathlib dependency traversal once per theorem is costly.
(ROOT / "Audit.lean").write_text(
    (ROOT / "BatchAxiomAudit.lean").read_text(encoding="utf-8"), encoding="utf-8"
)
audit = run(["lake", "env", "lean", "Audit.lean"], "axioms.log")
statement = run(["lake", "env", "lean", "StatementAudit.lean"], "statement_audit.log")
if "MAIN_ENTRY_HAS_NO_OUTER_PREMISES" not in statement:
    raise RuntimeError("The final statement gate did not certify the unconditional entrypoint")

axiom_union = sorted(set(re.findall(r"AUDIT_AXIOM\|([^\s|]+)", audit)))
audited_theorems = re.findall(r"AUDITED_THEOREMS\|(\d+)", audit)
audited_declarations = re.findall(r"AUDITED_DECLARATIONS\|(\d+)", audit)
if len(audited_theorems) != 1 or int(audited_theorems[0]) != len(theorems):
    raise RuntimeError("Axiom collector did not cover the complete theorem inventory")
if len(audited_declarations) != 1 or int(audited_declarations[0]) < len(theorems):
    raise RuntimeError("Axiom collector declaration coverage is incomplete")
standard = {"propext", "Classical.choice", "Quot.sound"}
unexpected = set(axiom_union) - standard
if unexpected:
    raise RuntimeError(f"Unexpected transitive axioms: {unexpected}")

# The proof sources must be the same bytes during build, inventory, statement
# review, and transitive dependency audit.
for item in sources + driver_sources:
    if hashlib.sha256((ROOT / item["file"]).read_bytes()).hexdigest() != item["sha256"]:
        raise RuntimeError(f"Proof source changed during verification: {item['file']}")
revision = run(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], "mathlib_revision.log").strip()
if revision != "f897ebcf72cd16f89ab4577d0c826cd14afaafc7":
    raise RuntimeError(f"Unexpected Mathlib revision: {revision}")
tracked_changes = run(["git", "-C", ".lake/packages/mathlib", "diff", "--name-only", "HEAD"], "mathlib_source_status.log").strip()
if tracked_changes:
    raise RuntimeError(f"Mathlib source differs from the pinned revision: {tracked_changes}")

dependency_sources = []
for package in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
    name = package["name"]
    path = ".lake/packages/" + name
    rev = run(["git", "-C", path, "rev-parse", "HEAD"], f"dependency_{name}_revision.log").strip()
    changed = run(["git", "-C", path, "diff", "--name-only", "HEAD"], f"dependency_{name}_source_status.log").strip()
    if rev != package["rev"] or changed:
        raise RuntimeError(f"Dependency source differs from its pinned revision: {name}")
    dependency_sources.append({"name": name, "revision": rev, "tracked_source_changes": []})

report = {
    "verified_at_utc": datetime.now(timezone.utc).isoformat(),
    "lean_version": version,
    "mathlib_revision": "f897ebcf72cd16f89ab4577d0c826cd14afaafc7",
    "build_exit_code": 0,
    "axiom_audit_exit_code": 0,
    "statement_audit_exit_code": 0,
    "certified_entrypoint": MAIN_ENTRY,
    "main_has_no_outer_premises": True,
    "named_theorem_count": len(explicit_theorems),
    "all_module_theorem_count": len(theorems),
    "private_theorems_included": sum(name.startswith("_private.") for name in theorems),
    "module_count": len(sources),
    "modules_rebuilt_in_this_run": rebuilt_modules,
    "all_project_modules_rebuilt_in_this_run": len(rebuilt_modules) == len(sources),
    "theorem_inventory": [{"module": m, "name": n} for m, n in inventory],
    "proof_escape_tokens_found": [],
    "fatal_diagnostics_found": [],
    "all_project_declarations_audited": int(audited_declarations[0]),
    "transitive_axiom_union": axiom_union,
    "axiom_audit_method": "Official Lean.CollectAxioms.collect on the checked kernel environment, shared visited set over every project declaration",
    "sources": sources,
    "verification_driver_sources": driver_sources,
    "dependency_sources": dependency_sources,
    "scope": "Unconditional original continuous-space Coulomb counterexample with fixed positive rational geometry, all sufficiently large integer charges, actual isolated simple singlet operator ground state, global HF minimum over arbitrary complex spinors with unique closed-shell occupied plane, all spatial symmetries, and the same states' uniformly strictly negative kinetic-energy difference.",
}
(ROOT / "verification_report.json").write_text(
    json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
)
print(json.dumps({
    "build": "PASS",
    "axiom_audit": "PASS",
    "named_theorems": len(explicit_theorems),
    "all_module_theorems_audited": len(theorems),
    "modules": len(sources),
    "lean_version": version,
    "report": "verification_report.json",
}, ensure_ascii=False))

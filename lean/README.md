# Lean verification

The main entry is `Research.HFFullCounterexample.exists_full_coulomb_counterexample` in [HFFullCounterexample.lean](Research/HFFullCounterexample.lean). It states the continuum Coulomb existence theorem with a fixed rational nuclear shape, all sufficiently large integer charge multipliers, an isolated exact singlet ground state, and a unique global HF occupied plane over complex spin orbitals.

## Run

Install [Elan](https://github.com/leanprover/elan), Git, and Python 3. From this directory in a fresh checkout:

```sh
lake exe cache get
python3 verify.py
```

[lean-toolchain](lean-toolchain) selects Lean 4.24.0. [lake-manifest.json](lake-manifest.json) pins Mathlib to [f897ebcf72cd16f89ab4577d0c826cd14afaafc7](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and fixes its dependency revisions.

The driver builds the project, inventories its theorems, audits transitive axioms, checks the final statement, and writes `verification_report.json`. It replaces files in `logs/`, so use a fresh checkout to preserve the supplied records. Successful checks allow only `propext`, `Classical.choice`, and `Quot.sound`.

## Inspect the certificate

- [StatementAudit.lean](StatementAudit.lean) exposes the endpoint and physical definitions.
- [Recorded statement audit](logs/statement_audit.log) shows the existential theorem and its certificate fields.
- [Recorded build](logs/lake_build.log) and [axiom audit](logs/axioms.log) preserve the original verification evidence.

The certificate covers the main existence theorem. The auxiliary density analysis, explicit supplementary constants, and finite-basis calculations have the scopes stated in the [paper and supplement](../README.md).

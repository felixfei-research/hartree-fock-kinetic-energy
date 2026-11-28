"""Audit selected archived records without rerunning electronic structure.

Checks provenance and arithmetic/representation consistency, not the continuum
kinetic-energy sign or a global Hartree--Fock minimum.
"""
from pathlib import Path
import argparse
import csv
import hashlib
import json
import numpy as np

ROOT = Path(__file__).resolve().parents[1]

def load(path):
    return json.loads((ROOT/path).read_text())

def load_lines(path):
    return [json.loads(x) for x in (ROOT/path).read_text().splitlines() if x.strip()]

def close(a, b, tolerance=1e-12):
    assert abs(float(a)-float(b)) <= tolerance, (a, b, tolerance)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=Path, default=ROOT/"reruns")
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    extracted = load("EXTRACTION_MANIFEST.json")
    for entry in extracted["entries"]:
        path = ROOT/entry["destination"]
        assert hashlib.sha256(path.read_bytes()).hexdigest() == entry["destination_sha256"], path

    center_and_corners = load_lines("data/molecules/lowZ_robustness_qz.jsonl")
    center = next(x for x in center_and_corners if x["R_bohr"] == 1.8 and x["b_bohr"] == 2.7)
    corners = [x for x in center_and_corners if x is not center]
    assert len(corners) == 4
    distortions = load_lines("data/molecules/lowZ_3D_distortions.jsonl")
    assert len(distortions) == 5
    mixed = load("data/molecules/lowZ_interior_He5Z_HQZ.json")
    full = load("data/molecules/lowZ_interior_full5Z.json")
    aug = load("data/numerics/lowZ_interior_augQZ.json")
    forces = load("data/molecules/lowZ_main_interior_forces_qz.json")
    packed = center_and_corners+distortions+[mixed, full, aug]+forces["points"]
    for row in packed:
        assert row["system"] == "HeH3+3"
        assert [atom[0] for atom in row["geometry_bohr"]] == ["He", "H", "H", "H"]
        assert row["FCI_converged"]
        close(row["deltaT"], row["T_FCI"]-row["T_RHF"])
        close(row["pair_normalization"], 1)
        close(row["RDM_trace"], 2)
        close(sum(row["natural_occupations"]), 2, 1e-10)
        assert min(row["natural_occupations"]) >= -1e-10
        assert max(row["natural_occupations"]) <= 2+1e-10
        assert row["E_FCI"] <= row["E_RHF"]+1e-10

    tz = load("data/molecules/tz_reference.json")
    close(tz["reference_deltaT"], tz["reference_T"]-tz["T_HF"])
    sources = [dict(basis="cc-pVTZ", nao=56, E_RHF=tz["E_HF"], T_RHF=tz["T_HF"],
                    E_FCI=tz["reference_E"], T_FCI=tz["reference_T"],
                    deltaT=tz["reference_deltaT"], spin_hessian=tz["HF_spin_hessian"])]
    for row in [center, mixed, full, aug]:
        sources.append({**{k: row[k] for k in ["basis", "nao", "E_RHF", "T_RHF", "E_FCI", "T_FCI", "deltaT"]},
                        "spin_hessian": row["hessian_minima"]["rhf_to_uhf"]})
    with (ROOT/"data/main_basis_table.csv").open() as stream:
        delivered = list(csv.DictReader(stream))
    assert len(delivered) == len(sources) == 5
    for row, src in zip(delivered, sources):
        assert row["basis"] == src["basis"]
        for k in ["nao", "E_RHF", "T_RHF", "E_FCI", "T_FCI", "deltaT", "spin_hessian"]:
            close(row[k], src[k])
    with (args.output_dir/"main_basis_table.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(sources[0]))
        writer.writeheader()
        writer.writerows(sources)

    dense = load("data/numerics/independent_response.json")
    close(dense["archive_energy_difference"], dense["E_FCI_dense"]-tz["reference_E"])
    close(dense["archive_T_difference"], dense["T_FCI_dense"]-tz["reference_T"])
    close(dense["archive_deltaT_difference"], dense["deltaT_dense"]-tz["reference_deltaT"])
    close(dense["deltaT_dense"], dense["T_FCI_dense"]-dense["T_RHF"])
    for row in dense["response"]:
        for method in ["FCI", "RHF"]:
            derivative = (row[f"E_{method}_plus"]-row[f"E_{method}_minus"])/(2*row["step"])
            close(derivative, row[f"T_{method}_derivative"])
        close(row["deltaT_derivative"], row["T_FCI_derivative"]-row["T_RHF_derivative"])

    certificate = {}
    for key in ["tz", "qz"]:
        row = load(f"data/numerics/certificate_{key}.json")
        minimum_triplet = min(x["eigenvalue"] for x in row["sectors"]["triplet"])
        assert minimum_triplet < 0
        certificate[key] = {"minimum_triplet_diagnostic": minimum_triplet,
                            "sufficient_global_test_passes": False}

    ghf_tz = load("data/molecules/lowZ_interior_ghf_multistart.json")
    ghf_qz = load("data/numerics/ghf_qz_targeted.json")
    assert len(ghf_tz["runs"]) == 24 and all(x["converged"] for x in ghf_tz["runs"])
    assert len(ghf_qz["runs"]) == 5
    assert sum(x["converged"] for x in ghf_qz["runs"]) == 4
    assert len(ghf_qz["unfinished_starts"]) == 1
    for row in ghf_qz["runs"]:
        close(row["E_minus_RHF"], row["E"]-ghf_qz["E_RHF"])

    density = load("data/density/density_response.json")
    with np.load(ROOT/"data/density/density_matrices.npz") as arrays:
        for method in ["hf", "fci"]:
            dm = arrays[f"dm_{method}"]
            close(np.einsum("ij,ji", arrays["overlap"], dm), density[f"density_trace_{method.upper()}"])
            close(np.einsum("ij,ji", arrays["kinetic"], dm), density[f"T_{method.upper()}"])
        close(np.linalg.norm(arrays["pair_amplitude"]), 1)
        expected = arrays["mo_coeff"]@(2*arrays["pair_amplitude"]@arrays["pair_amplitude"].T)@arrays["mo_coeff"].T
        assert np.max(np.abs(expected-arrays["dm_fci"])) < 1e-12
    close(density["delta_T"], density["T_FCI"]-density["T_HF"])
    for row in density["quadrature"]:
        close(row["same_density_excess"], density["T_FCI"]-row["TW_FCI"])
        close(row["density_relaxation"], row["TW_FCI"]-density["T_HF"])
        close(row["same_density_excess"]+row["density_relaxation"], density["delta_T"])
    assert (ROOT/"data/density/DIAGNOSTIC_STATUS.md").exists()
    with np.load(ROOT/"data/density/density_slice.npz") as arrays:
        shape = (len(arrays["y"]), len(arrays["x"]))
        assert arrays["n_fci"].shape == arrays["n_hf"].shape == shape
        assert np.isfinite(arrays["n_fci"]).all() and np.isfinite(arrays["n_hf"]).all()

    pts, step = forces["points"], forces["step_bohr"]
    for method in ["FCI", "RHF"]:
        close(forces[f"dE_{method}_dR"], (pts[1][f"E_{method}"]-pts[0][f"E_{method}"])/(2*step))
        close(forces[f"dE_{method}_db"], (pts[3][f"E_{method}"]-pts[2][f"E_{method}"])/(2*step))
    response = 1.8*(forces["dE_FCI_dR"]-forces["dE_RHF_dR"])+2.7*(forces["dE_FCI_db"]-forces["dE_RHF_db"])
    close(response, forces["correlation_uniform_scale_derivative"])
    close(forces["deltaT_virial"], -(center["E_FCI"]-center["E_RHF"])-response)
    close(forces["virial_defect"], forces["deltaT_direct"]-forces["deltaT_virial"])

    report = {
        "status": "passed",
        "scope": "Archived data identities and selected-source provenance only; no new electronic-structure calculation or continuum certification.",
        "extraction_hashes_checked": len(extracted["entries"]),
        "packed_records_checked": len(packed),
        "basis_rows_checked": 5,
        "corner_points_checked": 4,
        "nonplanar_points_checked": 5,
        "dense_response_steps_checked": len(dense["response"]),
        "density_quadratures_checked": len(density["quadrature"]),
        "tz_ghf_starts": 24,
        "qz_completed_starts": 5,
        "qz_converged_starts": 4,
        "qz_unfinished_starts": 1,
        "failed_sufficient_tests": certificate,
        "rejected_relative_Fisher_fields_retained": True,
        "scientific_environment_record": dense["environment"],
    }
    (args.output_dir/"audit_data.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))

if __name__ == "__main__":
    main()

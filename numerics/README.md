# Numerical reproduction

These programs reproduce the finite-basis calculations and density analysis accompanying [the preprint](https://doi.org/10.5281/zenodo.24629774). The input is the two-electron, fixed-nucleus [HeH3]3+ geometry specified in the paper. The continuum existence proof is in the separate [Lean project](../lean/README.md).

## Environment

The archived calculations used Python 3.12.14, PySCF 2.15.1, NumPy 2.3.5, SciPy 1.17.0, and h5py 3.16.0. From this directory, prepare a Python 3.12 environment and install the pinned numerical dependencies:

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
```

## Check the archived results

```sh
python3 code/audit_data.py
python3 code/verify_symbolic.py
python3 code/make_figures.py
```

The data audit checks file provenance, energies, density matrices, response differences, and the five-row basis table. The symbolic check verifies the displayed algebraic constants and identities. Figure generation reads the archived data. These commands write to `reruns/`; they do not recompute electronic states or alter `data/`.

## Recompute electronic states

Run a full singlet calculation at the central geometry in the triple-zeta basis:

```sh
python3 code/molecules/packed_twoelectron.py --R 1.8 --b 2.7 --basis cc-pvtz --output reruns/cc-pVTZ.json
```

Use `cc-pvqz`, `cc-pv5z`, `He5Z_HQZ`, or `aug-cc-pvqz` for the other rows of the paper's basis table. All spatial functions of the selected basis are retained. The programs use two numerical threads; the larger bases need several GB of memory.

The independent full-matrix calculation and kinetic-coefficient response check use the triple-zeta basis:

```sh
python3 code/numerics/independent_response.py
```

Recompute the quadruple-zeta density matrices and quadratures:

```sh
python3 code/response_decomposition.py --basis cc-pvqz
```

Replay the saved nonplanar geometries using their explicit coordinates:

```sh
python3 code/molecules/replay_geometry_cases.py --input data/molecules/lowZ_3D_distortions.jsonl --output reruns/lowZ_3D_distortions.jsonl
```

## Reading the outputs

[The basis table](data/main_basis_table.csv) summarizes the central-geometry results. Raw molecular outputs are in `data/molecules/`; independent response, spectrum, and HF diagnostics are in `data/numerics/`. [EXTRACTION_MANIFEST.json](EXTRACTION_MANIFEST.json) records the provenance and hashes checked by the audit.

The two-term Weizsaecker decomposition is the reported density result. The exploratory relative-Fisher fields are retained with their [diagnostic status](data/density/DIAGNOSTIC_STATUS.md). Finite-basis calculations and local stability tests are supporting evidence, not the continuum or global generalized-HF certificate.

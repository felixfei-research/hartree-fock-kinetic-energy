# A Coulombic Disproof of the Hartree–Fock Kinetic-Energy Conjecture

- Felix Dongting Fei · [ORCID 0009-0000-8891-7101](https://orcid.org/0009-0000-8891-7101)

[Preprint (PDF)](preprint.pdf) · [Zenodo record](https://doi.org/10.5281/zenodo.24629774) · Repository release 1.0.1

This repository contains the continuum Coulomb counterexample, its Lean proof, and the separate finite-basis calculations accompanying the preprint.

## Materials

- [Supplementary material](supplement.pdf)
- [Lean proof and verification](lean/README.md)
- [Numerical calculations and data audit](numerics/README.md)

## Reproduction

Install [Elan](https://github.com/leanprover/elan), Git, and Python 3. From a fresh checkout:

```sh
cd lean
lake exe cache get
python3 verify.py
```

The [Lean guide](lean/README.md) identifies the theorem, pinned dependencies, and verification records. The [numerical guide](numerics/README.md) gives environment setup, data checks, figure generation, and recalculation commands.

## Citation

Please cite the preprint DOI [10.5281/zenodo.24629774](https://doi.org/10.5281/zenodo.24629774). [CITATION.cff](CITATION.cff) supplies the author and citation metadata.

## Author contributions

Felix Dongting Fei: Conceptualization; Methodology; Validation; Supervision; Project administration; Writing – review & editing. The author selected the research question, formulated the scientific objectives and strategy, set the verification criteria, directed the investigation and the extension to lower-charge systems, reviewed the results, integrated the findings, and revised the manuscript.

## Licenses

Original code and Lean sources: [Apache-2.0](LICENSE). Preprint and accompanying paper PDFs: [CC BY-NC-ND 4.0](LICENSE-paper.txt). Upstream dependencies retain their own licenses.

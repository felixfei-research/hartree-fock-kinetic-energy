# A Coulombic Disproof of the Hartree–Fock Kinetic-Energy Conjecture

- Felix Dongting Fei · [ORCID 0009-0000-8891-7101](https://orcid.org/0009-0000-8891-7101)

[Preprint (PDF)](preprint.pdf) · Version 1.0.1

## Author contributions

Felix Dongting Fei: Conceptualization; Methodology; Validation; Supervision; Project administration; Writing – review & editing. The author selected the research question, formulated the scientific objectives and strategy, set the verification criteria, directed the investigation and the extension to lower-charge systems, reviewed the results, integrated the findings, and revised the manuscript.

## AI disclosure

I used OpenAI ChatGPT (GPT-6 Astra Pro) and Codex (GPT-6.2 Astra) for literature analysis, proof development and checking, and numerical and verification code. ChatGPT assisted manuscript preparation. I directed the research and reviewed and revised the manuscript. The main theorem was verified in Lean.

## Reproduction

Install Lean via elan. The toolchain is pinned in `lean/lean-toolchain` and dependency commits in `lean/lake-manifest.json`. Run in a fresh checkout:

```sh
cd lean
python3 verify.py
```

Numerical inputs, archived outputs and scripts are in `numerics/`. From that directory, install `requirements.txt`, then run `python3 code/audit_data.py`.

## Licenses

Original code and Lean sources: [Apache-2.0](LICENSE). Preprint and accompanying paper PDFs: [CC BY-NC-ND 4.0](LICENSE-paper.txt). Upstream dependencies retain their own licenses.

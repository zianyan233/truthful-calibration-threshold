# An Exact Sublinear-Exponent Characterization for Approximately Truthful Calibration Measures

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24934448.svg)](https://doi.org/10.5281/zenodo.24934448)

**Yuanhongde Wang** · December 2026 · cs.GT / cs.DS · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)

For each prescribed nonnegative exponent $h(T)$, a complete and sound sequential calibration measure can have truthfulness factor at most $1+e^{-h(T)}$ exactly when $h(T)=o(T)$. Bounded scores attain these rates under any joint outcome law. The converse applies to nonnegative scores of unrestricted range even for independent outcomes and any two fixed, distinct interior report values. The definitions and benchmark come from Gokul, Hartline, Hu, Ullman, and Wu. [SODA 2027 preprint, version 2](https://arxiv.org/abs/2608.21348v2)

For the offline test pair in their Theorem 5.1, the optimal coefficient is $1/((1+q)^T-1)$. A shifted product score attains equality for every horizon. At $T=4$ and $q=1/2$ the coefficient improves from $1/16$ to $16/65$. A separate theorem gives the Gaussian transition for a bounded loss evaluated on one fixed offline pair. [Read the paper](paper/main.pdf)

## Files

| Artifact | Contents |
| --- | --- |
| [Manuscript](paper/main.tex) and [bibliography](paper/references.bib) | Proofs of the classification, the sharp coefficient, and the fixed-pair transition. Section 5 records the scope of the other research tracks. |
| [Lean formalization](lean/TruthfulCalibrationThreshold.lean) and [axiom report](lean/verification.log) | Finite identities, inequalities, and exact stopping-level comparisons. The asymptotic analysis is in the manuscript. |
| [Exact Python verifier](scripts/verify_probe.py) and [reference output](scripts/results.txt) | Rational enumeration of transcript laws and predictable deviations, endpoint witnesses, and every stopping level at horizons eight and nine. |
| [Build status](BUILD_STATUS.txt) | Tool versions, verification results, and local release status. |
| [Correspondence draft](docs/author_email_draft.md) | Local draft addressed to the five authors of the SODA paper. |

## Reproduce the checks

From the repository root, build the paper with pdfLaTeX and BibTeX.

```sh
(cd paper && pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

Check the Lean source using Lean 4.33.1 and Mathlib v4.33.1. The following command uses the existing Mathlib installation. Run it from this repository so that the source path resolves here.

```sh
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/TruthfulCalibrationThreshold.lean
```

Run the independent enumerator with Python 3.8 or later. It uses only the standard library. In Bash, the following pipeline checks the verifier exit status and compares its output byte for byte.

```bash
set -o pipefail
OPENBLAS_NUM_THREADS=1 python3 -B scripts/verify_probe.py | diff -u scripts/results.txt -
```

## Citation and licenses

Use the preferred preprint citation in [CITATION.cff](CITATION.cff) (Zenodo DOI: [`10.5281/zenodo.24934448`](https://doi.org/10.5281/zenodo.24934448)). [Preprint deposit metadata](.zenodo.json)

The manuscript and its source are © 2026 Yuanhongde Wang, licensed under [CC BY 4.0](paper/LICENSE). The verification software and its accompanying documentation are covered by the [MIT License](LICENSE).

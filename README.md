# Math projects

| Project | Manuscript | Reproduction |
| --- | --- | --- |
| [Counting permutations that need a third separable factor](projects/separable-factorizations/) | [Zenodo publication](https://doi.org/10.5281/zenodo.24955912) · [PDF](projects/separable-factorizations/preprint/run-bounds.pdf) | [Guide](projects/separable-factorizations/preprint/README.md) · [Review supplement](projects/separable-factorizations/preprint/run-bounds-supplement-2026-12-07.zip) |
| [Recognizing a product of two separable permutations in subexponential time](projects/two-factor-recognition/) | [PDF](projects/two-factor-recognition/preprint/recognition.pdf) · [Reserved Zenodo DOI](https://doi.org/10.5281/zenodo.25023175) | [Proof map and checks](projects/two-factor-recognition/preprint/README.md) |
| [Shared unknot diagrams can require quadratically many crossings](projects/shared-unknot/) | [Working PDF](projects/shared-unknot/preprint/shared-unknot.pdf) · [Four-crossing figure](projects/shared-unknot/preprint/figures/four-crossings.svg) | [Conventions and checks](projects/shared-unknot/preprint/README.md) |

The Zenodo paper completes the manuscript previously titled *Obstructions and run bounds for products of two separable permutations*. The published version is the baseline for the two working projects.

Each project keeps its proofs, manuscript, computational tools, and data together. The two working manuscripts use [shared Typst settings](shared/preprint.typ).

Keep working notes and publication plans in the local, Git-ignored `research/` directory. Manuscripts and the artifacts needed to reproduce them belong under `projects/`.

[Registry projects and archive instructions](SUBMISSION.md) give the exact claim scope, configuration paths and replay commands for all three manuscripts. Build the three commit-pinned Zenodo supplements with `python3 tools/package_supplements.py`. Repository code and proofs are [MIT licensed](LICENSE). The original counting publication and dated supplement were released under [CC BY 4.0](https://doi.org/10.5281/zenodo.24955912).

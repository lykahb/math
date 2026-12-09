# Counting permutations that need a third separable factor

The preprint counts permutations that require three separable factors in two families defined by bounds on the increasing runs of a permutation and its inverse.

[Read the preprint](preprint/run-bounds.pdf) or follow the [reproduction guide](preprint/README.md) for the theorem-to-code map, certificate checks, census, and typesetting commands. Run those commands from the directory containing this README.

| Directory | Contents |
| --- | --- |
| [lean/](lean/) | Lean proofs and four CNF/LRAT certificate pairs and their kernel-checked translations |
| [preprint/](preprint/) | Typst source, manuscript PDF, and reproduction guide |
| [code/](code/) | Python verifiers, certificate generator, and Rust census binaries' sources |
| [data/](data/) | Ten obstruction records, run-grid data, and reference tables |

[Registry statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Scope and provenance](formalization.yaml)

The current proof port compares both boxes in Theorem 1. It checks the finite exclusions from the published SAT traces using ordinary Lean terms. The unrestricted census remains a separate computation. The [original Zenodo deposit](https://doi.org/10.5281/zenodo.24955912) includes the earlier proof implementation.

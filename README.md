# Direct Products of Incomparable Indecomposable Cores Need Not Be Cores

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Source Problem:** [arXiv:1906.08371](https://arxiv.org/abs/1906.08371)  
**Read:** [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Okrasa and Rzą\.{z}ewski (2021) conjectured that the direct product $H_1 \times H_2$ of any two connected, directly indecomposable, incomparable cores $H_1$ and $H_2$ must again be a core. We disprove this conjecture with an explicit $34$-vertex construction: letting $M$ be the $11$-vertex Grötzsch graph with Mycielski apex $w$, the graph $B$ obtained from $K_3 \times M$ by adjoining a single vertex adjacent to the $3$-vertex fiber $V(K_3) \times \{w\}$ is a connected, directly indecomposable core incomparable with $K_3$, whereas $K_3 \times B$ retracts onto a $33$-vertex subgraph isomorphic to $K_3 \times M$.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module.
- **Versions.** Lean `v4.33.1` (`leanprover/lean4:v4.33.1`) and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Size.** 1 Lean module (614 lines total).

## What is proved

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel build | PASS — verified with `lake build` (`0` `sorry` in proof modules; axioms: `propext`, `Classical.choice`, `Quot.sound`). |
| Static anti-cheating scan | PASS (`files=1 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.33.1` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/okrasa-rzazewski-product-cores
cd okrasa-rzazewski-product-cores
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`OkrasaRzazewski/Proof.lean`](OkrasaRzazewski/Proof.lean) | Supporting Lean 4 proof modules |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.33.1` kernel;
- Mathlib (`0df444a360ea`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_okrasa_rzazewski_product_cores,
  author       = {Linh V. H. Le},
  title        = {Direct Products of Incomparable Indecomposable Cores Need Not Be Cores},
  year         = {2026},
  url          = {https://github.com/linh-math-proofs/okrasa-rzazewski-product-cores}
}
```

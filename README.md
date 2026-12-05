# Direct Products of Incomparable Indecomposable Cores Need Not Be Cores

**Author:** Linh V. H. Le · [Read the paper (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

Okrasa and Rzążewski (*Fine-grained complexity of the graph homomorphism problem for bounded-treewidth graphs*, SIAM J. Comput. 50(2) (2021), 487–508; `arXiv:1906.08371`, Conjecture 3) conjectured that the direct product $H_1 \times H_2$ of any two connected, directly indecomposable, incomparable cores is again a core. We disprove this with an explicit 34-vertex construction: taking the Grötzsch graph $M$ with Mycielski apex $w$ and adjoining one vertex $z$ adjacent to the fiber $V(K_3) \times \{w\}$ of $K_3 \times M$ gives a connected, directly indecomposable core $B_0$, incomparable with $K_3$, such that $K_3 \times B_0$ has a non-injective endomorphism. The note gives a complete, self-contained proof; this repository also contains a sorry-free Lean 4 formalization.

## Build and Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`):

```bash
tectonic NOTE.tex
lake exe cache get
lake build
python3 scripts/verify_alt.py
```

`OkrasaRzazewski/Statement.lean` states the conjecture's negation (`conjecture3_false`, with `sorry` as the placeholder); `OkrasaRzazewski/Proof.lean` proves it, using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).

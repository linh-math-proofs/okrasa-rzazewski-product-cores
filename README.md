# Direct Products of Incomparable Indecomposable Cores Need Not Be Cores

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806)) · [Read the manuscript (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

Okrasa and Rzążewski (*Fine-grained complexity of the graph homomorphism problem for bounded-treewidth graphs*, SIAM J. Comput. 50(2) (2021), 487–508; `arXiv:1906.08371`, Conjecture 3) conjectured that the direct product $H_1 \times H_2$ of any two connected, directly indecomposable, incomparable cores is again a core. We disprove this with an explicit 34-vertex construction: taking the Grötzsch graph $M$ with Mycielski apex $w$ and adjoining one vertex $z$ adjacent to the fiber $V(K_3) \times \{w\}$ of $K_3 \times M$ gives a connected, directly indecomposable core $B$ (with $|\operatorname{End}(B)| = |\operatorname{Aut}(B)| = 60$), incomparable with $K_3$, such that $K_3 \times B$ retracts from 102 vertices onto a 33-vertex copy of $K_3 \times M$. The manuscript gives a complete, self-contained proof; this repository also contains a sorry-free Lean 4 formalization and an independent Python verification script.

## Build and Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`):

```bash
tectonic NOTE.tex
lake exe cache get
lake build
python3 scripts/verify_alt.py
```

`OkrasaRzazewski/Proof.lean` proves the negation of Conjecture 3 (`conjecture3_false`) without `sorry`, using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `inboxforlinh@gmail.com` · Licensed under [Apache-2.0](LICENSE).

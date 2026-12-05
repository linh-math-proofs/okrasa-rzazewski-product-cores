import Mathlib

/-!
# Direct products of incomparable cores (`arXiv:1906.08371v3`, Conjecture 3)

Source: Karolina Okrasa and Paweł Rzążewski, "Fine-grained complexity of the graph homomorphism
problem for bounded-treewidth graphs", *SIAM Journal on Computing* 50(2) (2021) 487–508
(`doi:10.1137/20M1320146`; extended abstract in SODA 2020; preprint `arXiv:1906.08371v3`,
Section 5 "Conclusion", PDF page 19 of 22):

> **Conjecture 3.** Let `H₁` and `H₂` be connected, indecomposable, incomparable cores.
> Then `H₁ × H₂` is a core.

Conventions of the paper (Section 2): all graphs are finite and undirected, without parallel
edges. Loops are allowed, but a core with a loop is `K₁*` (one vertex with a loop), which is
comparable with every graph, so `H₁` and `H₂` are loopless and are modelled by `SimpleGraph`.
Loops matter only for the factors in the definition of "indecomposable".
-/

namespace OkrasaRzazewski190608371C3

/-- Direct (tensor, categorical) product `G × H` (Section 2.2): `(x₁, y₁) ~ (x₂, y₂)` iff
`x₁ ~ x₂` in `G` and `y₁ ~ y₂` in `H`. -/
def directProd {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- `G` is a core (Section 2.1): every endomorphism of `G` is an automorphism. For a finite
graph an endomorphism is an automorphism iff it is a bijection on vertices, and this holds for
all endomorphisms iff `G` has no homomorphism to a proper subgraph. -/
def IsCore {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ f : G →g G, Function.Bijective f

/-- The graph with loops given by the symmetric relation `r` is `K₁*`: it has exactly one
vertex, and that vertex has a loop. -/
def IsLoopedPoint {α : Type} (r : α → α → Prop) : Prop :=
  (∃ a : α, ∀ b : α, b = a) ∧ ∀ a : α, r a a

/-- `G` is directly indecomposable (Section 2.2): whenever `G` is isomorphic to a direct product
`H₁ × H₂` of finite graphs that may have loops (symmetric relations `r`, `s`), one of the two
factors is `K₁*`. -/
def Indecomposable {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ (α β : Type) [Finite α] [Finite β] (r : α → α → Prop) (s : β → β → Prop),
    (∀ a b, r a b → r b a) → (∀ a b, s a b → s b a) →
    Nonempty (G.Adj ≃r fun p q : α × β => r p.1 q.1 ∧ s p.2 q.2) →
    IsLoopedPoint r ∨ IsLoopedPoint s

/-- `arXiv:1906.08371v3`, Conjecture 3 (PDF page 19): the direct product of two connected,
indecomposable, incomparable cores is a core. "Incomparable" means that neither graph has a
homomorphism to the other. -/
def Conjecture3 : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (H₁ : SimpleGraph V) (H₂ : SimpleGraph W),
    H₁.Connected → H₂.Connected → Indecomposable H₁ → Indecomposable H₂ →
    IsCore H₁ → IsCore H₂ → IsEmpty (H₁ →g H₂) → IsEmpty (H₂ →g H₁) →
    IsCore (directProd H₁ H₂)

/-! Frozen target, negative resolution of Conjecture 3: some pair of connected, indecomposable,
incomparable cores has a direct product that is not a core. -/

theorem conjecture3_false : ¬ Conjecture3 := by
  sorry

end OkrasaRzazewski190608371C3

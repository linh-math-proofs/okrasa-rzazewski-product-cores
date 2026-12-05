import Mathlib

/-!
# Conjecture 3 of `arXiv:1906.08371v3` is false (lane1, fiber-contraction counterexample)

Counterexample: `H₁ = K₃` and `H₂ =` a core of the 34-vertex graph
`B₀ = (K₃ × M) ∪ {z}`, where `M` is the Grötzsch graph and `z` is joined to the fiber
`K₃ × {apex}`.

* `B₀` is connected, triangle-free and not 3-colourable (a 3-colouring is non-injective on the
  apex fiber because of `z`; non-injectivity spreads along the edges of `M`; a repeated value on
  each fiber is a proper 3-colouring of `M`).
* `B` = image of an endomorphism of `B₀` with the fewest image points: a core, connected,
  triangle-free, not 3-colourable. It contains `z`, and `z` has at most 3 neighbours, so `B` is
  directly indecomposable (a factor would have a vertex of degree 1, which gives a loop or a fold).
* If `K₃ × B` were a core, `(i, b) ↦ (i, e (cᵢ b))` (`cᵢ` collapses every fiber to its `i`-th point)
  would be injective, so `B` would meet each fiber at most once and would be 3-colourable.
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

/-! ### 1. `K₃` -/

theorem isCore_top {V : Type} [Finite V] : IsCore (⊤ : SimpleGraph V) := by
  intro f
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hadj : (⊤ : SimpleGraph V).Adj (f a) (f b) := f.map_adj ((SimpleGraph.top_adj a b).mpr hne)
    exact hadj.ne hab
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

theorem isLoopedPoint_of_card_eq_one {α : Type} {r : α → α → Prop} (h1 : Nat.card α = 1)
    {a b : α} (hab : r a b) : IsLoopedPoint r := by
  obtain ⟨hsub, ⟨c⟩⟩ := Nat.card_eq_one_iff_unique.mp h1
  refine ⟨⟨c, fun d => Subsingleton.elim d c⟩, fun d => ?_⟩
  rw [Subsingleton.elim d a]
  rwa [Subsingleton.elim b a] at hab

theorem indecomposable_K3 : Indecomposable (⊤ : SimpleGraph (Fin 3)) := by
  intro α β _ _ r s _ _ ⟨e⟩
  have hcard : Nat.card α * Nat.card β = 3 := by
    rw [← Nat.card_prod, ← Nat.card_congr e.toEquiv]
    simp
  have h01 : r (e 0).1 (e 1).1 ∧ s (e 0).2 (e 1).2 :=
    e.map_rel_iff.mpr ((SimpleGraph.top_adj (0 : Fin 3) 1).mpr (by decide))
  have hdvd : Nat.card α ∣ 3 := ⟨_, hcard.symm⟩
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exact Or.inl (isLoopedPoint_of_card_eq_one h1 h01.1)
  · have hb : Nat.card β = 1 := by
      rw [h3] at hcard
      omega
    exact Or.inr (isLoopedPoint_of_card_eq_one hb h01.2)

/-! ### 2. The Grötzsch graph (Mycielskian of `C₅`): `0..4` cycle, `5..9` copies, `10` apex -/

/-- Neighbour lists of the Grötzsch graph. -/
def grN (n : ℕ) : List ℕ :=
  match n with
  | 0 => [1, 4, 6, 9]
  | 1 => [0, 2, 5, 7]
  | 2 => [1, 3, 6, 8]
  | 3 => [2, 4, 7, 9]
  | 4 => [3, 0, 8, 5]
  | 5 => [1, 4, 10]
  | 6 => [0, 2, 10]
  | 7 => [1, 3, 10]
  | 8 => [2, 4, 10]
  | 9 => [3, 0, 10]
  | _ => [5, 6, 7, 8, 9]

/-- Adjacency of the Grötzsch graph, as a Boolean. -/
def grB (x y : Fin 11) : Bool := (grN x.val).contains y.val

theorem grB_symm : ∀ x y : Fin 11, grB x y = true → grB y x = true := by decide

theorem gr_tri : ∀ x y z : Fin 11, grB x y = true → grB y z = true → grB x z = true → False := by
  decide

theorem gr_dist : ∀ x : Fin 11,
    x = 10 ∨ grB 10 x = true ∨ ∃ y : Fin 11, grB 10 y = true ∧ grB y x = true := by decide

/-- The Grötzsch graph is not 3-colourable (Mycielski's argument: recolour the cycle vertices that
carry the apex colour by the colour of their copies; this 2-colours `C₅`). -/
theorem gr_not3 (f : Fin 11 → Fin 3) (hf : ∀ x y : Fin 11, grB x y = true → f x ≠ f y) : False := by
  have two : ∀ c x y z : Fin 3, x ≠ c → y ≠ c → z ≠ c → x ≠ y → y ≠ z → x = z := by
    intro c x y z h1 h2 h3 h4 h5
    have hc := c.isLt
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    have h1' : x.val ≠ c.val := fun h => h1 (Fin.ext h)
    have h2' : y.val ≠ c.val := fun h => h2 (Fin.ext h)
    have h3' : z.val ≠ c.val := fun h => h3 (Fin.ext h)
    have h4' : x.val ≠ y.val := fun h => h4 (Fin.ext h)
    have h5' : y.val ≠ z.val := fun h => h5 (Fin.ext h)
    apply Fin.ext
    omega
  have gstep : ∀ c a a' b b' : Fin 3, a ≠ a' → b ≠ a' → a ≠ b' →
      (if a = c then b else a) ≠ (if a' = c then b' else a') := by decide
  have gne : ∀ c a b : Fin 3, b ≠ c → (if a = c then b else a) ≠ c := by decide
  have n0 := gne (f 10) (f 0) (f 5) (hf 5 10 (by decide))
  have n1 := gne (f 10) (f 1) (f 6) (hf 6 10 (by decide))
  have n2 := gne (f 10) (f 2) (f 7) (hf 7 10 (by decide))
  have n3 := gne (f 10) (f 3) (f 8) (hf 8 10 (by decide))
  have n4 := gne (f 10) (f 4) (f 9) (hf 9 10 (by decide))
  have s01 := gstep (f 10) (f 0) (f 1) (f 5) (f 6) (hf 0 1 (by decide)) (hf 5 1 (by decide))
    (hf 0 6 (by decide))
  have s12 := gstep (f 10) (f 1) (f 2) (f 6) (f 7) (hf 1 2 (by decide)) (hf 6 2 (by decide))
    (hf 1 7 (by decide))
  have s23 := gstep (f 10) (f 2) (f 3) (f 7) (f 8) (hf 2 3 (by decide)) (hf 7 3 (by decide))
    (hf 2 8 (by decide))
  have s34 := gstep (f 10) (f 3) (f 4) (f 8) (f 9) (hf 3 4 (by decide)) (hf 8 4 (by decide))
    (hf 3 9 (by decide))
  have s40 := gstep (f 10) (f 4) (f 0) (f 9) (f 5) (hf 4 0 (by decide)) (hf 9 0 (by decide))
    (hf 4 5 (by decide))
  have e02 := two _ _ _ _ n0 n1 n2 s01 s12
  have e24 := two _ _ _ _ n2 n3 n4 s23 s34
  exact s40 (e02.trans e24).symm

/-! ### 3. The graph `B₀ = (K₃ × Grötzsch) ∪ {z}` -/

/-- Vertices of `B₀`: `none` is `z`, `some (i, h)` is the vertex `(i, h)` of `K₃ × M`. -/
abbrev BV : Type := Option (Fin 3 × Fin 11)

/-- Adjacency of `B₀`. -/
def b0Adj : BV → BV → Prop
  | some (i, h), some (j, k) => i ≠ j ∧ grB h k = true
  | none, some (_, k) => k = 10
  | some (_, h), none => h = 10
  | none, none => False

theorem b0Adj_symm : ∀ p q : BV, b0Adj p q → b0Adj q p
  | some (_, h), some (_, k), hh =>
      (show _ ≠ _ ∧ grB k h = true from ⟨(show _ ≠ _ ∧ grB h k = true from hh).1.symm,
        grB_symm h k (show _ ≠ _ ∧ grB h k = true from hh).2⟩)
  | none, some (_, _), hh => hh
  | some (_, _), none, hh => hh
  | none, none, hh => hh

theorem b0Adj_irrefl : ∀ p : BV, ¬ b0Adj p p
  | some (_, h), hh => (show _ ≠ _ ∧ grB h h = true from hh).1 rfl
  | none, hh => hh

/-- `B₀`: the direct product `K₃ × M` plus a vertex `z` joined to the fiber over the apex. -/
def B0 : SimpleGraph BV where
  Adj := b0Adj
  symm := ⟨b0Adj_symm⟩
  loopless := ⟨b0Adj_irrefl⟩

theorem B0_ss {i j : Fin 3} {h k : Fin 11} :
    B0.Adj (some (i, h)) (some (j, k)) ↔ (i ≠ j ∧ grB h k = true) := Iff.rfl

theorem B0_ns {j : Fin 3} {k : Fin 11} : B0.Adj none (some (j, k)) ↔ k = 10 := Iff.rfl

theorem B0_sn {i : Fin 3} {h : Fin 11} : B0.Adj (some (i, h)) none ↔ h = 10 := Iff.rfl

theorem B0_nn : ¬ B0.Adj none none := fun h => h

/-- `B₀` is triangle-free. -/
theorem b0_tri : ∀ p q r : BV, B0.Adj p q → B0.Adj q r → B0.Adj p r → False
  | some (_, h), some (_, k), some (_, m), h1, h2, h3 =>
      gr_tri h k m (B0_ss.mp h1).2 (B0_ss.mp h2).2 (B0_ss.mp h3).2
  | none, some (_, k), some (_, m), h1, h2, h3 => by
      have h1' : k = 10 := B0_ns.mp h1
      have h3' : m = 10 := B0_ns.mp h3
      have h2' := (B0_ss.mp h2).2
      subst h1' h3'
      exact absurd h2' (by decide)
  | some (_, h), none, some (_, m), h1, h2, h3 => by
      have h1' : h = 10 := B0_sn.mp h1
      have h2' : m = 10 := B0_ns.mp h2
      have h3' := (B0_ss.mp h3).2
      subst h1' h2'
      exact absurd h3' (by decide)
  | some (_, h), some (_, k), none, h1, h2, h3 => by
      have h2' : k = 10 := B0_sn.mp h2
      have h3' : h = 10 := B0_sn.mp h3
      have h1' := (B0_ss.mp h1).2
      subst h2' h3'
      exact absurd h1' (by decide)
  | none, none, _, h1, _, _ => B0_nn h1
  | none, some _, none, _, _, h3 => B0_nn h3
  | some _, none, none, _, h2, _ => B0_nn h2

/-- `B₀` is not 3-colourable. -/
theorem b0_not3 (f : BV → Fin 3) (hf : ∀ p q : BV, B0.Adj p q → f p ≠ f q) : False := by
  have miss : ∀ (h k : Fin 11) (i j : Fin 3), i ≠ j → f (some (i, h)) = f (some (j, h)) →
      grB h k = true → ∀ l : Fin 3, f (some (l, k)) ≠ f (some (i, h)) := by
    intro h k i j hij heq hadj l
    by_cases hli : l = i
    · have hlj : l ≠ j := fun hlj => hij (hli.symm.trans hlj)
      rw [heq]
      exact hf (some (l, k)) (some (j, h)) (B0_ss.mpr ⟨hlj, grB_symm h k hadj⟩)
    · exact hf (some (l, k)) (some (i, h)) (B0_ss.mpr ⟨hli, grB_symm h k hadj⟩)
  have flat_of_miss : ∀ (k : Fin 11) (v : Fin 3), (∀ l : Fin 3, f (some (l, k)) ≠ v) →
      ∃ i j : Fin 3, i ≠ j ∧ f (some (i, k)) = f (some (j, k)) := by
    intro k v hv
    have hninj : ¬ Function.Injective (fun l : Fin 3 => f (some (l, k))) := by
      intro hinj
      obtain ⟨l, hl⟩ := (Finite.injective_iff_surjective.mp hinj) v
      exact hv l hl
    rw [Function.not_injective_iff] at hninj
    obtain ⟨i, j, hij, hne⟩ := hninj
    exact ⟨i, j, hne, hij⟩
  have flat10 : ∃ i j : Fin 3, i ≠ j ∧ f (some (i, 10)) = f (some (j, 10)) :=
    flat_of_miss 10 (f none) (fun l => (hf none (some (l, 10)) (B0_ns.mpr rfl)).symm)
  have step : ∀ h k : Fin 11, grB h k = true →
      (∃ i j : Fin 3, i ≠ j ∧ f (some (i, h)) = f (some (j, h))) →
      (∃ i j : Fin 3, i ≠ j ∧ f (some (i, k)) = f (some (j, k))) := by
    rintro h k hadj ⟨i, j, hij, heq⟩
    exact flat_of_miss k _ (miss h k i j hij heq hadj)
  have allflat : ∀ x : Fin 11, ∃ i j : Fin 3, i ≠ j ∧ f (some (i, x)) = f (some (j, x)) := by
    intro x
    rcases gr_dist x with hx | hx | ⟨y, hy, hyx⟩
    · rw [hx]; exact flat10
    · exact step 10 x hx flat10
    · exact step y x hyx (step 10 y hy flat10)
  choose I J hIJ hEq using allflat
  refine gr_not3 (fun x => f (some (I x, x))) (fun x y hxy => ?_)
  exact (miss x y (I x) (J x) (hIJ x) (hEq x) hxy (I y)).symm

/-- Every vertex of `B₀` is joined to `z` by a walk. -/
theorem B0_reach : ∀ p : BV, B0.Reachable none p := by
  intro p
  rcases p with _ | ⟨k, x⟩
  · exact SimpleGraph.Reachable.refl _
  · have hk : ∀ k : Fin 3, k + 1 ≠ k := by decide
    rcases gr_dist x with hx | hx | ⟨y, hy, hyx⟩
    · exact SimpleGraph.Adj.reachable (B0_ns.mpr hx)
    · have h1 : B0.Adj none (some (k + 1, 10)) := B0_ns.mpr rfl
      have h2 : B0.Adj (some (k + 1, 10)) (some (k, x)) := B0_ss.mpr ⟨hk k, hx⟩
      exact h1.reachable.trans h2.reachable
    · have h1 : B0.Adj none (some (k + 1 + 1, 10)) := B0_ns.mpr rfl
      have h2 : B0.Adj (some (k + 1 + 1, 10)) (some (k + 1, y)) := B0_ss.mpr ⟨hk (k + 1), hy⟩
      have h3 : B0.Adj (some (k + 1, y)) (some (k, x)) := B0_ss.mpr ⟨hk k, hyx⟩
      exact (h1.reachable.trans h2.reachable).trans h3.reachable

/-! ### 4. Cores of finite graphs -/

/-- Every finite graph has an endomorphism whose image induces a core. -/
theorem exists_core {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ φ : G →g G, IsCore (G.induce (Set.range φ)) := by
  classical
  have hex : ∃ n : ℕ, ∃ φ : G →g G, (Set.range φ).ncard = n := ⟨_, SimpleGraph.Hom.id, rfl⟩
  obtain ⟨φ, hφ⟩ := Nat.find_spec hex
  refine ⟨φ, fun g => ?_⟩
  have hsurj : Function.Surjective g := by
    by_contra hns
    obtain ⟨b, hb⟩ := not_forall.mp hns
    let ψ : G →g G :=
      ⟨fun v => (g ⟨φ v, v, rfl⟩).val, fun {a c} hac => g.map_adj (φ.map_adj hac)⟩
    have hsub : Set.range ψ ⊂ Set.range φ := by
      rw [Set.ssubset_def]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, rfl⟩
        exact (g ⟨φ v, v, rfl⟩).property
      · intro hsup
        obtain ⟨v, hv⟩ := hsup b.property
        exact hb ⟨⟨φ v, v, rfl⟩, Subtype.ext hv⟩
    have hlt : (Set.range ψ).ncard < (Set.range φ).ncard :=
      Set.ncard_lt_ncard hsub (Set.toFinite _)
    have hmin : Nat.find hex ≤ (Set.range ψ).ncard := Nat.find_min' hex ⟨ψ, rfl⟩
    omega
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-! ### 5. A core with a vertex of degree `≤ 3` is directly indecomposable -/

theorem caseA {α β : Type} (r : α → α → Prop) (s : β → β → Prop)
    (hr : ∀ a b, r a b → r b a) (hs : ∀ a b, s a b → s b a)
    (hinj : ∀ T : α × β → α × β,
      (∀ p q : α × β, r p.1 q.1 ∧ s p.2 q.2 → r (T p).1 (T q).1 ∧ s (T p).2 (T q).2) →
      Function.Injective T)
    (r0 r1 : α) (s0 s1 : β) (h01 : r r0 r1) (hs01 : s s0 s1)
    (huniq : ∀ a, r r0 a → a = r1) : IsLoopedPoint r ∨ IsLoopedPoint s := by
  classical
  by_cases h10 : r1 = r0
  · -- loop at `r0`: collapse the first coordinate
    left
    have hloop : r r0 r0 := by
      have h := h01
      rw [h10] at h
      exact h
    have hT := hinj (fun p => (r0, p.2)) (fun p q hpq => ⟨hloop, hpq.2⟩)
    have hall : ∀ a : α, a = r0 := by
      intro a
      have h := hT (a₁ := (a, s0)) (a₂ := (r0, s0)) rfl
      exact congrArg Prod.fst h
    refine ⟨⟨r0, hall⟩, fun a => ?_⟩
    rw [hall a]
    exact hloop
  · by_cases hex : ∃ r2, r r1 r2 ∧ r2 ≠ r0
    · -- fold `r0` onto `r2`
      exfalso
      obtain ⟨r2, h12, h20⟩ := hex
      have hT := hinj (fun p => if p.1 = r0 then (r2, p.2) else p) (by
        intro p q hpq
        by_cases hp : p.1 = r0
        · have h := hpq.1
          rw [hp] at h
          have hq1 : q.1 = r1 := huniq _ h
          have hq : q.1 ≠ r0 := by rw [hq1]; exact h10
          simp only [if_pos hp, if_neg hq]
          exact ⟨by rw [hq1]; exact hr _ _ h12, hpq.2⟩
        · by_cases hq : q.1 = r0
          · have h := hpq.1
            rw [hq] at h
            have hp1 : p.1 = r1 := huniq _ (hr _ _ h)
            simp only [if_neg hp, if_pos hq]
            exact ⟨by rw [hp1]; exact h12, hpq.2⟩
          · simp only [if_neg hp, if_neg hq]
            exact hpq)
      have h := hT (a₁ := (r0, s0)) (a₂ := (r2, s0)) (by simp [h20])
      exact h20 (congrArg Prod.fst h).symm
    · -- `{r0, r1}` is an isolated edge: collapse it, so `β` is a point
      right
      have hiso : ∀ r2, r r1 r2 → r2 = r0 := by
        intro r2 h
        by_contra hne
        exact hex ⟨r2, h, hne⟩
      have hr10 : r r1 r0 := hr _ _ h01
      have hT := hinj (fun p => if p.1 = r0 then (r0, s0) else if p.1 = r1 then (r1, s1) else p) (by
        intro p q hpq
        by_cases hp : p.1 = r0
        · have h := hpq.1
          rw [hp] at h
          have hq1 : q.1 = r1 := huniq _ h
          have hq0 : q.1 ≠ r0 := by rw [hq1]; exact h10
          simp only [if_pos hp, if_neg hq0, if_pos hq1]
          exact ⟨h01, hs01⟩
        · by_cases hp1 : p.1 = r1
          · have h := hpq.1
            rw [hp1] at h
            have hq0 : q.1 = r0 := hiso _ h
            simp only [if_neg hp, if_pos hp1, if_pos hq0]
            exact ⟨hr10, hs _ _ hs01⟩
          · have hq0 : q.1 ≠ r0 := by
              intro hq
              have h := hpq.1
              rw [hq] at h
              exact hp1 (huniq _ (hr _ _ h))
            have hq1 : q.1 ≠ r1 := by
              intro hq
              have h := hpq.1
              rw [hq] at h
              exact hp (hiso _ (hr _ _ h))
            simp only [if_neg hp, if_neg hp1, if_neg hq0, if_neg hq1]
            exact hpq)
      have hall : ∀ y : β, y = s0 := by
        intro y
        have h := hT (a₁ := (r0, y)) (a₂ := (r0, s0)) (by simp)
        exact congrArg Prod.snd h
      refine ⟨⟨s0, hall⟩, fun a => ?_⟩
      have h := hs01
      rw [hall s1] at h
      rw [hall a]
      exact h

theorem indec_of_core {W : Type} (G : SimpleGraph W) (hc : IsCore G) (z : W)
    (hz1 : ∃ y, G.Adj z y)
    (hz4 : ∀ y1 y2 y3 y4, G.Adj z y1 → G.Adj z y2 → G.Adj z y3 → G.Adj z y4 →
      y1 = y2 ∨ y1 = y3 ∨ y1 = y4 ∨ y2 = y3 ∨ y2 = y4 ∨ y3 = y4) : Indecomposable G := by
  intro α β _ _ r s hr hs ⟨e⟩
  classical
  have hinj : ∀ T : α × β → α × β,
      (∀ p q : α × β, r p.1 q.1 ∧ s p.2 q.2 → r (T p).1 (T q).1 ∧ s (T p).2 (T q).2) →
      Function.Injective T := by
    intro T hT
    let f : G →g G := ⟨fun w => e.symm (T (e w)), fun {a b} hab => by
      have h1 : r (e a).1 (e b).1 ∧ s (e a).2 (e b).2 := e.map_rel_iff.mpr hab
      have h2 := hT _ _ h1
      have h3 : r (e (e.symm (T (e a)))).1 (e (e.symm (T (e b)))).1 ∧
          s (e (e.symm (T (e a)))).2 (e (e.symm (T (e b)))).2 := by
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact h2
      exact e.map_rel_iff.mp h3⟩
    have hf : Function.Injective f := (hc f).1
    intro p q hpq
    have h4 : f (e.symm p) = f (e.symm q) := by
      show e.symm (T (e (e.symm p))) = e.symm (T (e (e.symm q)))
      rw [e.apply_symm_apply, e.apply_symm_apply, hpq]
    exact e.symm.injective (hf h4)
  obtain ⟨y0, hy0⟩ := hz1
  have h1 : r (e z).1 (e y0).1 ∧ s (e z).2 (e y0).2 := e.map_rel_iff.mpr hy0
  have hnb : ∀ a b, r (e z).1 a → s (e z).2 b → G.Adj z (e.symm (a, b)) := by
    intro a b ha hb
    have h3 : r (e z).1 (e (e.symm (a, b))).1 ∧ s (e z).2 (e (e.symm (a, b))).2 := by
      rw [e.apply_symm_apply]
      exact ⟨ha, hb⟩
    exact e.map_rel_iff.mp h3
  by_cases hA : ∀ a, r (e z).1 a → a = (e y0).1
  · exact caseA r s hr hs hinj (e z).1 (e y0).1 (e z).2 (e y0).2 h1.1 h1.2 hA
  · by_cases hB : ∀ b, s (e z).2 b → b = (e y0).2
    · have hinj' : ∀ T : β × α → β × α,
          (∀ p q : β × α, s p.1 q.1 ∧ r p.2 q.2 → s (T p).1 (T q).1 ∧ r (T p).2 (T q).2) →
          Function.Injective T := by
        intro T hT
        have h := hinj (fun p => ((T (p.2, p.1)).2, (T (p.2, p.1)).1))
          (fun p q hpq => (hT (p.2, p.1) (q.2, q.1) ⟨hpq.2, hpq.1⟩).symm)
        intro p q hpq
        have h5 := h (a₁ := (p.2, p.1)) (a₂ := (q.2, q.1)) (by
          show ((T p).2, (T p).1) = ((T q).2, (T q).1)
          rw [hpq])
        exact Prod.ext (congrArg Prod.snd h5) (congrArg Prod.fst h5)
      exact (caseA s r hs hr hinj' (e z).2 (e y0).2 (e z).1 (e y0).1 h1.2 h1.1 hB).symm
    · exfalso
      obtain ⟨a, ha⟩ := not_forall.mp hA
      obtain ⟨ha1, ha2⟩ := Classical.not_imp.mp ha
      obtain ⟨b, hb⟩ := not_forall.mp hB
      obtain ⟨hb1, hb2⟩ := Classical.not_imp.mp hb
      have key := hz4 _ _ _ _ (hnb _ _ h1.1 h1.2) (hnb _ _ h1.1 hb1) (hnb _ _ ha1 h1.2)
        (hnb _ _ ha1 hb1)
      rcases key with h | h | h | h | h | h
      · exact hb2 (congrArg Prod.snd (e.symm.injective h)).symm
      · exact ha2 (congrArg Prod.fst (e.symm.injective h)).symm
      · exact ha2 (congrArg Prod.fst (e.symm.injective h)).symm
      · exact ha2 (congrArg Prod.fst (e.symm.injective h)).symm
      · exact ha2 (congrArg Prod.fst (e.symm.injective h)).symm
      · exact hb2 (congrArg Prod.snd (e.symm.injective h)).symm

/-! ### 6. The core `B` of `B₀` -/

/-- The corestriction of an endomorphism to its image. -/
def eHom (φ : B0 →g B0) : B0 →g B0.induce (Set.range φ) :=
  ⟨fun v => ⟨φ v, v, rfl⟩, fun {_ _} hab => φ.map_adj hab⟩

theorem B_not3 (φ : B0 →g B0) (g : ↥(Set.range φ) → Fin 3)
    (hg : ∀ a b, (B0.induce (Set.range φ)).Adj a b → g a ≠ g b) : False :=
  b0_not3 (fun p => g (eHom φ p)) (fun _ _ hpq => hg _ _ ((eHom φ).map_adj hpq))

theorem none_mem (φ : B0 →g B0) : (none : BV) ∈ Set.range φ := by
  by_contra hn
  have hsome : ∀ p, ∃ i h, φ p = some (i, h) := by
    intro p
    rcases hφp : φ p with _ | ⟨i, h⟩
    · exact absurd ⟨p, hφp⟩ hn
    · exact ⟨i, h, rfl⟩
  choose I H hIH using hsome
  refine b0_not3 I (fun p q hpq => ?_)
  have h := φ.map_adj hpq
  rw [hIH p, hIH q] at h
  exact (B0_ss.mp h).1

theorem B_conn (φ : B0 →g B0) : (B0.induce (Set.range φ)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨eHom φ none⟩⟩
  obtain ⟨_, x, rfl⟩ := u
  obtain ⟨_, y, rfl⟩ := v
  have hxy : B0.Reachable x y := (B0_reach x).symm.trans (B0_reach y)
  exact hxy.map (eHom φ)

theorem B_noK3 (φ : B0 →g B0) :
    IsEmpty ((⊤ : SimpleGraph (Fin 3)) →g B0.induce (Set.range φ)) := by
  refine ⟨fun g => ?_⟩
  have h01 : B0.Adj (g 0).val (g 1).val :=
    g.map_adj ((SimpleGraph.top_adj (0 : Fin 3) 1).mpr (by decide))
  have h12 : B0.Adj (g 1).val (g 2).val :=
    g.map_adj ((SimpleGraph.top_adj (1 : Fin 3) 2).mpr (by decide))
  have h02 : B0.Adj (g 0).val (g 2).val :=
    g.map_adj ((SimpleGraph.top_adj (0 : Fin 3) 2).mpr (by decide))
  exact b0_tri _ _ _ h01 h12 h02

theorem B_noHomK3 (φ : B0 →g B0) :
    IsEmpty (B0.induce (Set.range φ) →g (⊤ : SimpleGraph (Fin 3))) := by
  refine ⟨fun g => ?_⟩
  exact B_not3 φ g (fun a b hab => (SimpleGraph.top_adj _ _).mp (g.map_adj hab))

theorem B_indec (φ : B0 →g B0) (hc : IsCore (B0.induce (Set.range φ))) :
    Indecomposable (B0.induce (Set.range φ)) := by
  have hz : (none : BV) ∈ Set.range φ := none_mem φ
  refine indec_of_core _ hc ⟨none, hz⟩ ?_ ?_
  · by_contra hno
    apply B_not3 φ (fun b => match b.val with
      | some (j, _) => j
      | none => 0)
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rcases a with _ | ⟨i, h⟩ <;> rcases b with _ | ⟨j, k⟩
    · exact absurd hab B0_nn
    · exact (hno ⟨_, hab⟩).elim
    · exact (hno ⟨_, hab.symm⟩).elim
    · exact (B0_ss.mp hab).1
  · intro y1 y2 y3 y4 h1 h2 h3 h4
    have aux : ∀ y : ↥(Set.range φ), (B0.induce (Set.range φ)).Adj ⟨none, hz⟩ y →
        ∃ i : Fin 3, y.val = some (i, 10) := by
      rintro ⟨y, hy⟩ hadj
      rcases y with _ | ⟨i, k⟩
      · exact absurd hadj B0_nn
      · have hk : k = 10 := (B0_ns (j := i) (k := k)).mp hadj
        subst hk
        exact ⟨i, rfl⟩
    obtain ⟨i1, e1⟩ := aux y1 h1
    obtain ⟨i2, e2⟩ := aux y2 h2
    obtain ⟨i3, e3⟩ := aux y3 h3
    obtain ⟨i4, e4⟩ := aux y4 h4
    have pig : ∀ i1 i2 i3 i4 : Fin 3,
        i1 = i2 ∨ i1 = i3 ∨ i1 = i4 ∨ i2 = i3 ∨ i2 = i4 ∨ i3 = i4 := by decide
    rcases pig i1 i2 i3 i4 with h | h | h | h | h | h
    · left; exact Subtype.ext (by rw [e1, e2, h])
    · right; left; exact Subtype.ext (by rw [e1, e3, h])
    · right; right; left; exact Subtype.ext (by rw [e1, e4, h])
    · right; right; right; left; exact Subtype.ext (by rw [e2, e3, h])
    · right; right; right; right; left; exact Subtype.ext (by rw [e2, e4, h])
    · right; right; right; right; right; exact Subtype.ext (by rw [e3, e4, h])

/-- Collapse every fiber of `K₃ × M` to its `i`-th point; `z` is fixed. -/
def fcol (i : Fin 3) : BV → BV
  | some (_, h) => some (i, h)
  | none => none

theorem fcol_adj (i j : Fin 3) (hij : i ≠ j) :
    ∀ p q : BV, B0.Adj p q → B0.Adj (fcol i p) (fcol j q)
  | some (_, _), some (_, _), h => B0_ss.mpr ⟨hij, (B0_ss.mp h).2⟩
  | none, some (_, _), h => B0_ns.mpr (B0_ns.mp h)
  | some (_, _), none, h => B0_sn.mpr (B0_sn.mp h)
  | none, none, h => (B0_nn h).elim

theorem prod_not_core (φ : B0 →g B0) :
    ¬ IsCore (directProd (⊤ : SimpleGraph (Fin 3)) (B0.induce (Set.range φ))) := by
  intro hcore
  classical
  let F : directProd (⊤ : SimpleGraph (Fin 3)) (B0.induce (Set.range φ)) →g
      directProd (⊤ : SimpleGraph (Fin 3)) (B0.induce (Set.range φ)) :=
    ⟨fun x => (x.1, eHom φ (fcol x.1 x.2.val)), fun {x y} hxy =>
      ⟨hxy.1, (eHom φ).map_adj
        (fcol_adj x.1 y.1 ((SimpleGraph.top_adj _ _).mp hxy.1) x.2.val y.2.val hxy.2)⟩⟩
  have hF : Function.Injective F := (hcore F).1
  have uniq : ∀ (b b' : ↥(Set.range φ)) (j j' : Fin 3) (h : Fin 11),
      b.val = some (j, h) → b'.val = some (j', h) → b = b' := by
    intro b b' j j' h hb hb'
    have h1 : F (0, b) = F (0, b') := by
      show ((0 : Fin 3), eHom φ (fcol 0 b.val)) = ((0 : Fin 3), eHom φ (fcol 0 b'.val))
      rw [hb, hb']
      rfl
    exact congrArg Prod.snd (hF h1)
  apply B_not3 φ (fun b => match b.val with
    | some (j, _) => j
    | none => if (some ((0 : Fin 3), (10 : Fin 11)) : BV) ∈ Set.range φ then 1 else 0)
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  rcases a with _ | ⟨i, h⟩ <;> rcases b with _ | ⟨j, k⟩
  · exact absurd hab B0_nn
  · have hk : k = 10 := (B0_ns (j := j) (k := k)).mp hab
    subst hk
    show (if (some ((0 : Fin 3), (10 : Fin 11)) : BV) ∈ Set.range φ then (1 : Fin 3) else 0) ≠ j
    by_cases h0 : (some ((0 : Fin 3), (10 : Fin 11)) : BV) ∈ Set.range φ
    · rw [if_pos h0]
      have h2 := uniq ⟨some (0, 10), h0⟩ ⟨some (j, 10), hb⟩ 0 j 10 rfl rfl
      have hj : (0 : Fin 3) = j := congrArg Prod.fst (Option.some.inj (congrArg Subtype.val h2))
      subst hj
      decide
    · rw [if_neg h0]
      intro hj
      subst hj
      exact h0 hb
  · have hh : h = 10 := (B0_sn (i := i) (h := h)).mp hab
    subst hh
    show i ≠ (if (some ((0 : Fin 3), (10 : Fin 11)) : BV) ∈ Set.range φ then (1 : Fin 3) else 0)
    by_cases h0 : (some ((0 : Fin 3), (10 : Fin 11)) : BV) ∈ Set.range φ
    · rw [if_pos h0]
      have h2 := uniq ⟨some (0, 10), h0⟩ ⟨some (i, 10), ha⟩ 0 i 10 rfl rfl
      have hi : (0 : Fin 3) = i := congrArg Prod.fst (Option.some.inj (congrArg Subtype.val h2))
      subst hi
      decide
    · rw [if_neg h0]
      intro hi
      subst hi
      exact h0 ha
  · exact (B0_ss.mp hab).1

/-! ### 7. The frozen target -/

theorem conjecture3_false : ¬ Conjecture3 := by
  intro hC
  obtain ⟨φ, hφ⟩ := exists_core B0
  exact prod_not_core φ (hC (Fin 3) (↥(Set.range φ)) ⊤ (B0.induce (Set.range φ))
    SimpleGraph.connected_top (B_conn φ) indecomposable_K3 (B_indec φ hφ) isCore_top hφ
    (B_noK3 φ) (B_noHomK3 φ))

end OkrasaRzazewski190608371C3

/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.RS.Realization
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Finset.Sort
public import HomIndist.Basic.Treewidth

/-!
# The witness graph for `(r,S)`-line graphs

Let `n = rm`, with the vertices of `K_n` labelled by `Fin m × Fin r`. The *partition cliques*
`P_a = {a} × Fin r` partition them. A *cross clique* is given by a strictly increasing
`c₁ : Fin r → Fin m` and any `c₂ : Fin r → Fin r`; it is the clique `{(c₁ i, c₂ i)}`, which meets
`r` distinct partition cliques in one vertex each. The witness graph `G*` joins each partition
clique to every cross clique it meets (Definition 5.10 of arXiv:2611.05366v1, with all cross
cliques).

* `canonIsoTopRS`: the canonical expansion of `G*` is `K_n` (Proposition 5.11), by the realization
  criterion: every vertex `(a, p)` is carried by `P_a` and by cross cliques adjacent to `P_a`, and
  when `m ≥ r` every two vertices of `K_n` lie in a common partition or cross clique.
* `treewidthLE_rsWitness`: `tw(G*) ≤ m - 1` when `m ≥ r + 1` (Lemma 5.12, upper bound), by the star
  decomposition with the partition cliques at the centre and `{Q} ∪ N(Q)` at the leaf of each cross
  clique `Q`.
-/

@[expose] public section

namespace WLTransfer

open SimpleGraph HomIndist Relation

variable (r m : ℕ)

/-- Cross cliques: `c.1` is strictly increasing, and the clique is `{(c.1 i, c.2 i)}`. -/
abbrev Cross := {c : (Fin r → Fin m) × (Fin r → Fin r) // StrictMono c.1}

/-- Vertices of the witness graph: partition cliques and cross cliques. -/
inductive RSWV : Type
  | part (a : Fin m)
  | cross (c : Cross r m)

/-- The vertices of the witness graph as a sum type. -/
def RSWV.equivSum : RSWV r m ≃ Fin m ⊕ Cross r m where
  toFun
    | .part a => .inl a
    | .cross c => .inr c
  invFun
    | .inl a => .part a
    | .inr c => .cross c
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

noncomputable instance : Fintype (Cross r m) := Fintype.ofFinite _

noncomputable instance : Fintype (RSWV r m) := Fintype.ofEquiv _ (RSWV.equivSum r m).symm

noncomputable instance : LinearOrder (RSWV r m) :=
  LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)

/-- The labelled slots: the vertices of `K_n` that a clique consists of. -/
def rsTup : RSWV r m → Fin r → Fin m × Fin r
  | .part a => fun i => (a, i)
  | .cross c => fun i => (c.1.1 i, c.1.2 i)

/-- The partition clique `P_a` meets the cross clique `c`. -/
def Meets (a : Fin m) (c : Cross r m) : Prop := ∃ i, c.1.1 i = a

/-- The witness graph `G*`. -/
def rsWitness : SimpleGraph (RSWV r m) :=
  SimpleGraph.fromRel fun x y => ∃ a c, x = .part a ∧ y = .cross c ∧ Meets r m a c

variable {r m}

theorem rsWitness_adj_part_cross {a : Fin m} {c : Cross r m} :
    (rsWitness r m).Adj (.part a) (.cross c) ↔ Meets r m a c := by
  simp only [rsWitness, fromRel_adj, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  constructor
  · rintro (⟨a', c', h1, h2, h⟩ | ⟨a', c', h1, h2, h⟩)
    · cases h1; cases h2; exact h
    · cases h1
  · exact fun h => Or.inl ⟨a, c, rfl, rfl, h⟩

theorem rsWitness_adj_cases {x y : RSWV r m} (h : (rsWitness r m).Adj x y) :
    (∃ a c, x = .part a ∧ y = .cross c ∧ Meets r m a c) ∨
      (∃ a c, y = .part a ∧ x = .cross c ∧ Meets r m a c) := by
  simp only [rsWitness, fromRel_adj] at h
  exact h.2

theorem rsTup_injective (u : RSWV r m) : Function.Injective (rsTup r m u) := by
  cases u with
  | part a => exact fun i j h => (Prod.ext_iff.1 h).2
  | cross c => exact fun i j h => c.2.injective (Prod.ext_iff.1 h).1

/-- Every vertex carrying the label `x` reaches `P_{x.1}` within the Krausz class of `x`. -/
theorem reflTransGen_part {x : Fin m × Fin r} {u : RSWV r m} (hu : ∃ i, rsTup r m u i = x) :
    ReflTransGen (LabelAdj (rsWitness r m) (rsTup r m) x) u (.part x.1) := by
  obtain ⟨i, hi⟩ := hu
  cases u with
  | part a =>
    have : a = x.1 := (Prod.ext_iff.1 hi).1
    rw [this]
  | cross c =>
    refine ReflTransGen.single ⟨(rsWitness_adj_part_cross.2 ⟨i, ?_⟩).symm, ⟨i, hi⟩, x.2, rfl⟩
    exact (Prod.ext_iff.1 hi).1

theorem labelAdj_symm (x : Fin m × Fin r) {a b : RSWV r m}
    (h : LabelAdj (rsWitness r m) (rsTup r m) x a b) :
    LabelAdj (rsWitness r m) (rsTup r m) x b a :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem rsWitness_conn (x : Fin m × Fin r) (u w : RSWV r m) (hu : ∃ i, rsTup r m u i = x)
    (hw : ∃ j, rsTup r m w j = x) : ReflTransGen (LabelAdj (rsWitness r m) (rsTup r m) x) u w :=
  (reflTransGen_part hu).trans (by
    have hrev : ∀ a b, ReflTransGen (LabelAdj (rsWitness r m) (rsTup r m) x) a b →
        ReflTransGen (LabelAdj (rsWitness r m) (rsTup r m) x) b a := by
      intro a b h
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ hbc ih => exact ReflTransGen.head (labelAdj_symm x hbc) ih
    exact hrev _ _ (reflTransGen_part hw))

theorem rsWitness_cov (hr : 2 ≤ r) (hm : r ≤ m) (x y : Fin m × Fin r) (_hxy : x ≠ y) :
    ∃ u i j, rsTup r m u i = x ∧ rsTup r m u j = y := by
  classical
  by_cases h : x.1 = y.1
  · exact ⟨.part x.1, x.2, y.2, rfl, Prod.ext h rfl⟩
  · obtain ⟨T, hT, hTc⟩ := Finset.exists_superset_card_eq (s := {x.1, y.1}) (n := r)
      (by rw [Finset.card_pair h]; exact hr) (by simpa using hm)
    let e := T.orderEmbOfFin hTc
    have hrange : ∀ z ∈ T, ∃ i, e i = z := fun z hz => by
      have : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hz
      exact this
    obtain ⟨i, hi⟩ := hrange x.1 (hT (by simp))
    obtain ⟨j, hj⟩ := hrange y.1 (hT (by simp))
    have hij : j ≠ i := fun h' => h (by rw [← hi, ← hj, h'])
    refine ⟨.cross ⟨(e, fun l => if l = i then x.2 else y.2), e.strictMono⟩, i, j, ?_, ?_⟩
    · simp [rsTup, hi]
    · simp [rsTup, hj, hij]

/-- The canonical expansion of `G*` is `K_n` on the labels (Proposition 5.11). -/
noncomputable def canonIsoTopRS (hr : 2 ≤ r) (hm : r ≤ m) :
    gexGraph (rsWitness r m) (canonAssign (rsWitness r m) (rsTup r m)) ≃g
      (⊤ : SimpleGraph (Fin m × Fin r)) :=
  canonIsoTop rsTup_injective rsWitness_conn (fun x => ⟨.part x.1, x.2, rfl⟩)
    (rsWitness_cov hr hm)

theorem gexLoopless_rsWitness :
    GexLoopless (rsWitness r m) (canonAssign (rsWitness r m) (rsTup r m)) :=
  gexLoopless_canonAssign rsTup_injective

/-- The bags of the star decomposition of `G*`. -/
noncomputable def rsBag : Option (Cross r m) → Finset (RSWV r m)
  | none => Finset.univ.image RSWV.part
  | some c => insert (.cross c) (Finset.univ.image fun i => RSWV.part (c.1.1 i))

theorem mem_rsBag_none {w : RSWV r m} : w ∈ rsBag none ↔ ∃ a, w = .part a := by
  simp [rsBag, eq_comm]

theorem mem_rsBag_some {w : RSWV r m} {c : Cross r m} :
    w ∈ rsBag (some c) ↔ w = .cross c ∨ ∃ i, w = .part (c.1.1 i) := by
  simp [rsBag, eq_comm]

/-- `tw(G*) ≤ m - 1` for `m ≥ r + 1` (Lemma 5.12, upper bound). -/
theorem treewidthLE_rsWitness (hm : r + 1 ≤ m) : TreewidthLE (rsWitness r m) (m - 1) := by
  classical
  rw [treewidthLE_iff]
  refine ⟨Option (Cross r m), inferInstance, starGraph none, rsBag,
    ⟨isTree_starGraph none, ?_, ?_, ?_, ?_⟩⟩
  · rintro (a | c)
    · exact ⟨none, mem_rsBag_none.2 ⟨a, rfl⟩⟩
    · exact ⟨some c, mem_rsBag_some.2 (Or.inl rfl)⟩
  · intro u v h
    rcases rsWitness_adj_cases h with ⟨a, c, rfl, rfl, i, hi⟩ | ⟨a, c, rfl, rfl, i, hi⟩
    · exact ⟨some c, mem_rsBag_some.2 (Or.inr ⟨i, by rw [hi]⟩), mem_rsBag_some.2 (Or.inl rfl)⟩
    · exact ⟨some c, mem_rsBag_some.2 (Or.inl rfl), mem_rsBag_some.2 (Or.inr ⟨i, by rw [hi]⟩)⟩
  · intro w
    rw [connected_iff_exists_forall_reachable]
    cases w with
    | part a =>
      refine ⟨⟨none, mem_rsBag_none.2 ⟨a, rfl⟩⟩, fun t => ?_⟩
      rcases t with ⟨_ | c, ht⟩
      · exact Reachable.refl _
      · exact Adj.reachable (by simp [starGraph_adj])
    | cross c =>
      refine ⟨⟨some c, mem_rsBag_some.2 (Or.inl rfl)⟩, fun t => ?_⟩
      rcases t with ⟨_ | c', ht⟩
      · obtain ⟨a, ha⟩ := mem_rsBag_none.1 ht
        cases ha
      · rcases mem_rsBag_some.1 ht with h | ⟨i, h⟩
        · cases h; exact Reachable.refl _
        · cases h
  · rintro (_ | c)
    · calc (rsBag (r := r) (m := m) none).card ≤ (Finset.univ : Finset (Fin m)).card :=
            Finset.card_image_le
        _ ≤ m - 1 + 1 := by rw [Finset.card_univ, Fintype.card_fin]; omega
    · calc (rsBag (some c)).card ≤
            (Finset.univ.image fun i => RSWV.part (r := r) (m := m) (c.1.1 i)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin r)).card + 1 := by
            gcongr
            exact Finset.card_image_le
        _ ≤ m - 1 + 1 := by rw [Finset.card_univ, Fintype.card_fin]; omega

end WLTransfer

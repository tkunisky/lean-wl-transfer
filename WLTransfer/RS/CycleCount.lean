/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.RS.CycleGraph
public import WLTransfer.Expansion.Quotient
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Counting identifications in a realizing assignment of the cycle

Let `g` be an assignment for the cycle `C_n` whose expansion is loopless. The *support* of a class
`z` of slots is the set of vertices `v` with a slot in `z`.

* Each vertex lies in exactly `r` supports, so the supports have total size `rn`.
* The identifications of class `z` are at most the number of cycle edges inside its support,
  `#{v ∈ supp z | v + 1 ∈ supp z}`, and at least `|supp z| - 1`, since they connect the support.

This file proves these facts (Lemma 5.21 of arXiv:2611.05366v1); `CycleArc.lean` adds the arc
packing argument.
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist Relation Finset

variable {r q : ℕ} {g : OEdge (cyc q) → Finset (Fin r × Fin r)}

/-! ### Oriented edges of the cycle -/

theorem oEdge_cyc_cases (e : OEdge (cyc q)) : e.1.2 = e.1.1 + 1 ∨ e.1.1 = e.1.2 + 1 :=
  (cyc_adj.1 e.2.2).2

/-- The edge `e` is `{low e, low e + 1}`. -/
@[expose] def low (e : OEdge (cyc q)) : Fin (q + 1) := by
  classical
  exact if e.1.2 = e.1.1 + 1 then e.1.1 else e.1.2

theorem low_ends (e : OEdge (cyc q)) :
    (e.1.1 = low e ∧ e.1.2 = low e + 1) ∨ (e.1.2 = low e ∧ e.1.1 = low e + 1) := by
  unfold low
  split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, (oEdge_cyc_cases e).resolve_left h⟩

theorem eq_of_low_eq {e e' : OEdge (cyc q)} (h : low e = low e') : e = e' := by
  have h1 := e.2.1
  have h2 := e'.2.1
  apply Subtype.ext
  rcases low_ends e with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases low_ends e' with ⟨a', b'⟩ | ⟨a', b'⟩
  · exact Prod.ext (by rw [a, a', h]) (by rw [b, b', h])
  · rw [a, b] at h1; rw [a', b', ← h] at h2; exact absurd h1 (lt_asymm h2)
  · rw [a, b] at h1; rw [a', b', ← h] at h2; exact absurd h1 (lt_asymm h2)
  · exact Prod.ext (by rw [b, b', h]) (by rw [a, a', h])

/-! ### Supports -/

variable (g) in
/-- The class of a slot. -/
abbrev ccls (x : Fin (q + 1) × Fin r) : GexV (cyc q) g := Quot.mk _ x

variable (g) in
/-- The support of a class: the vertices with a slot in it. -/
noncomputable def supp (z : GexV (cyc q) g) : Finset (Fin (q + 1)) := by
  classical
  exact univ.filter fun v => ∃ i, ccls g (v, i) = z

theorem mem_supp {z : GexV (cyc q) g} {v : Fin (q + 1)} :
    v ∈ supp g z ↔ ∃ i, ccls g (v, i) = z := by
  classical
  simp [supp]

theorem supp_nonempty (z : GexV (cyc q) g) : (supp g z).Nonempty := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep z
  exact ⟨x.1, mem_supp.2 ⟨x.2, rfl⟩⟩

variable (hL : GexLoopless (cyc q) g)
include hL

theorem slot_eq_of_ccls_eq {v : Fin (q + 1)} {i j : Fin r} (h : ccls g (v, i) = ccls g (v, j)) :
    i = j := by
  by_contra hij
  exact hL v i j hij h

open scoped Classical in
/-- Each vertex lies in exactly `r` supports. -/
theorem card_filter_mem_supp [Fintype (GexV (cyc q) g)]
    (v : Fin (q + 1)) : (univ.filter fun z : GexV (cyc q) g => v ∈ supp g z).card = r := by
  have : (univ.filter fun z : GexV (cyc q) g => v ∈ supp g z) =
      univ.image fun i => ccls g (v, i) := by
    ext z
    simp [mem_supp]
  rw [this, card_image_of_injective _ fun i j h => slot_eq_of_ccls_eq hL h, card_univ,
    Fintype.card_fin]

open scoped Classical in
/-- The supports have total size `r n`. -/
theorem sum_card_supp [Fintype (GexV (cyc q) g)] :
    ∑ z : GexV (cyc q) g, (supp g z).card = r * (q + 1) := by
  have h : ∀ z : GexV (cyc q) g, (supp g z).card =
      ∑ v : Fin (q + 1), if v ∈ supp g z then 1 else 0 := by
    intro z
    rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← sum_filter, ← card_eq_sum_ones, card_filter_mem_supp hL, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm]


omit hL in
open Fin.NatCast in
/-- A nonempty set of vertices closed under `v ↦ v + 1` is everything. -/
theorem eq_univ_of_add_one_mem {A : Finset (Fin (q + 1))} (hA : A.Nonempty)
    (hcl : ∀ v ∈ A, v + 1 ∈ A) : A = univ := by
  obtain ⟨a, ha⟩ := hA
  have hk : ∀ k : ℕ, a + (Nat.cast k : Fin (q + 1)) ∈ A := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have := hcl _ ih
      rwa [Nat.cast_succ, ← add_assoc]
  refine eq_univ_of_forall fun w => ?_
  have := hk (w - a).val
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at this

/-! ### Identifications of a class -/

open scoped Classical

omit hL in
variable (g) in
/-- All identifications, as pairs `(e, p)` with `p ∈ g e`. -/
noncomputable def pairs : Finset (Σ _e : OEdge (cyc q), Fin r × Fin r) := univ.sigma g

omit hL in
variable (g) in
/-- The class an identification belongs to. -/
def pclass (x : Σ _e : OEdge (cyc q), Fin r × Fin r) : GexV (cyc q) g := ccls g (x.1.1.1, x.2.1)

omit hL in
variable (g) in
/-- The identifications of class `z`. -/
noncomputable def pairsOf (z : GexV (cyc q) g) : Finset (Σ _e : OEdge (cyc q), Fin r × Fin r) :=
  (pairs g).filter (pclass g · = z)

omit hL in
theorem mem_pairs {x : Σ _e : OEdge (cyc q), Fin r × Fin r} : x ∈ pairs g ↔ x.2 ∈ g x.1 := by
  simp [pairs]

omit hL in
theorem mem_pairsOf {z : GexV (cyc q) g} {x : Σ _e : OEdge (cyc q), Fin r × Fin r} :
    x ∈ pairsOf g z ↔ x ∈ pairs g ∧ pclass g x = z := by
  unfold pairsOf
  exact mem_filter

omit hL in
theorem pclass_snd {x : Σ _e : OEdge (cyc q), Fin r × Fin r} (hx : x ∈ pairs g) :
    ccls g (x.1.1.2, x.2.2) = pclass g x :=
  (Quot.sound ⟨x.1, mem_pairs.1 hx, rfl, rfl⟩).symm

omit hL in
theorem total_pairs : ∑ e, (g e).card = (pairs g).card := by
  rw [pairs, card_sigma]

omit hL in
theorem sum_card_pairsOf [Fintype (GexV (cyc q) g)] :
    ∑ z : GexV (cyc q) g, (pairsOf g z).card = (pairs g).card := by
  rw [card_eq_sum_card_fiberwise (f := pclass g) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  congr 1

/-- Upper bound: the identifications of class `z` inject into the cycle edges inside its
support. -/
theorem card_pairsOf_le (z : GexV (cyc q) g) :
    (pairsOf g z).card ≤ ((supp g z).filter fun v => v + 1 ∈ supp g z).card := by
  refine card_le_card_of_injOn (fun x => low x.1) ?_ ?_
  · intro x hx
    rw [mem_coe, mem_pairsOf] at hx
    have h1 : x.1.1.1 ∈ supp g z := mem_supp.2 ⟨x.2.1, hx.2⟩
    have h2 : x.1.1.2 ∈ supp g z := mem_supp.2 ⟨x.2.2, (pclass_snd hx.1).trans hx.2⟩
    rw [mem_coe, mem_filter]
    show low x.1 ∈ supp g z ∧ low x.1 + 1 ∈ supp g z
    rcases low_ends x.1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨by rw [← a]; exact h1, by rw [← b]; exact h2⟩
    · exact ⟨by rw [← a]; exact h2, by rw [← b]; exact h1⟩
  · rintro ⟨e, p⟩ hx ⟨e', p'⟩ hy hxy
    rw [mem_coe, mem_pairsOf] at hx hy
    obtain rfl := eq_of_low_eq hxy
    have h1 : p.1 = p'.1 := slot_eq_of_ccls_eq hL (hx.2.trans hy.2.symm)
    have h2 : p.2 = p'.2 := slot_eq_of_ccls_eq hL
      (((pclass_snd hx.1).trans hx.2).trans ((pclass_snd hy.1).trans hy.2).symm)
    rw [Prod.ext h1 h2]

omit hL in
variable (g) in
/-- The graph on the support of `z` whose edges are the identifications of class `z`. -/
def zGraph (z : GexV (cyc q) g) : SimpleGraph (supp g z) :=
  SimpleGraph.fromRel fun a b => ∃ x ∈ pairsOf g z, x.1.1.1 = a.1 ∧ x.1.1.2 = b.1

omit hL in
theorem zGraph_preconnected (z : GexV (cyc q) g) : (zGraph g z).Preconnected := by
  have key : ∀ x y : Fin (q + 1) × Fin r, EqvGen (gexRel (cyc q) g) x y → ccls g x = z →
      ∀ (ha : x.1 ∈ supp g z) (hb : y.1 ∈ supp g z),
        (zGraph g z).Reachable ⟨x.1, ha⟩ ⟨y.1, hb⟩ := by
    intro x y h
    induction h with
    | rel x y hxy =>
      intro hx ha hb
      obtain ⟨e, hp, h1, h2⟩ := hxy
      refine Adj.reachable ?_
      refine ⟨fun h => ?_, Or.inl ⟨⟨e, (x.2, y.2)⟩, ?_, h1.symm, h2.symm⟩⟩
      · have := e.2.2.ne
        rw [← h1, ← h2] at this
        exact this (congrArg Subtype.val h)
      · rw [mem_pairsOf, mem_pairs]
        refine ⟨hp, ?_⟩
        rw [← hx, pclass, show x = (x.1, x.2) from rfl, h1]
    | refl => intro _ _ _; exact Reachable.refl _
    | symm x y h ih =>
      intro hy ha hb
      exact (ih ((Quot.eqvGen_sound h).trans hy) hb ha).symm
    | trans x y w h₁ h₂ ih₁ ih₂ =>
      intro hx ha hb
      have hy : ccls g y = z := (Quot.eqvGen_sound h₁).symm.trans hx
      exact (ih₁ hx ha (mem_supp.2 ⟨y.2, hy⟩)).trans (ih₂ hy _ hb)
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨i, hi⟩ := mem_supp.1 ha
  obtain ⟨j, hj⟩ := mem_supp.1 hb
  exact key (a, i) (b, j) (Quot.eqvGen_exact (hi.trans hj.symm)) hi ha hb

omit hL in
theorem zGraph_connected (z : GexV (cyc q) g) : (zGraph g z).Connected := by
  obtain ⟨v, hv⟩ := supp_nonempty z
  have : Nonempty (supp g z) := ⟨⟨v, hv⟩⟩
  exact ⟨zGraph_preconnected z⟩

omit hL in
theorem natCard_edgeSet_zGraph_le (z : GexV (cyc q) g) :
    Nat.card (zGraph g z).edgeSet ≤ (pairsOf g z).card := by
  have hmem1 : ∀ x ∈ pairsOf g z, x.1.1.1 ∈ supp g z := fun x hx => by
    rw [mem_pairsOf] at hx
    exact mem_supp.2 ⟨x.2.1, hx.2⟩
  have hmem2 : ∀ x ∈ pairsOf g z, x.1.1.2 ∈ supp g z := fun x hx => by
    rw [mem_pairsOf] at hx
    exact mem_supp.2 ⟨x.2.2, (pclass_snd hx.1).trans hx.2⟩
  let f : {x // x ∈ pairsOf g z} → (zGraph g z).edgeSet := fun x =>
    ⟨s(⟨x.1.1.1.1, hmem1 x.1 x.2⟩, ⟨x.1.1.1.2, hmem2 x.1 x.2⟩), by
      refine ⟨fun h => x.1.1.2.2.ne (congrArg Subtype.val h), Or.inl ⟨x.1, x.2, rfl, rfl⟩⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨-, ⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩⟩ := he
      · exact ⟨⟨x, hx⟩, Subtype.ext (by simp only [f]; congr 1 <;> exact Subtype.ext ‹_›)⟩
      · refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
        simp only [f]
        rw [Sym2.eq_swap]
        congr 1 <;> exact Subtype.ext ‹_›
  calc Nat.card (zGraph g z).edgeSet ≤ Nat.card {x // x ∈ pairsOf g z} :=
        Nat.card_le_card_of_surjective f hf
    _ = (pairsOf g z).card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

omit hL in
/-- Lower bound: the identifications of class `z` connect its support. -/
theorem card_supp_le (z : GexV (cyc q) g) : (supp g z).card ≤ (pairsOf g z).card + 1 := by
  have h := (zGraph_connected z).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h.trans (by have := natCard_edgeSet_zGraph_le z; omega)

omit hL in
/-- Walking inside the support along cycle edges. -/
theorem reflTransGen_supp (z : GexV (cyc q) g) {a b : Fin (q + 1)} (ha : a ∈ supp g z)
    (hb : b ∈ supp g z) :
    ReflTransGen (fun u v => u ∈ supp g z ∧ v ∈ supp g z ∧ (cyc q).Adj u v) a b := by
  have h := (reachable_iff_reflTransGen _ _).1 (zGraph_preconnected z ⟨a, ha⟩ ⟨b, hb⟩)
  refine ReflTransGen.lift Subtype.val (fun u v huv => ⟨u.2, v.2, ?_⟩) _ _ h
  obtain ⟨-, ⟨x, -, h1, h2⟩ | ⟨x, -, h1, h2⟩⟩ := huv
  · rw [← h1, ← h2]; exact x.1.2.2
  · rw [← h1, ← h2]; exact x.1.2.2.symm

end WLTransfer

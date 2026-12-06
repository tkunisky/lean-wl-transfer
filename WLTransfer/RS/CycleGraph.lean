/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.Expansion.Identity
public import HomIndist.Basic.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# The cycle `C_n` on `Fin n`

`cyc q` is the cycle on `Fin (q + 1)`, with `v` adjacent to `v + 1`. We show `tw(C_n) ≤ 2` with the
path decomposition with bags `{0, i, i + 1}`, and that the oriented edges are in bijection with the
vertices via `v ↦ {v, v + 1}`.
-/

@[expose] public section

namespace WLTransfer

open SimpleGraph HomIndist

variable {q : ℕ}

/-- `(a + b).val` is `a.val + b.val`, possibly reduced by `q + 1`. -/
theorem fin_val_add (a b : Fin (q + 1)) :
    (a + b).val = a.val + b.val ∨ (a + b).val + (q + 1) = a.val + b.val := by
  rw [Fin.val_add]
  by_cases h : a.val + b.val < q + 1
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem fin_val_one (hq : 1 ≤ q) : (1 : Fin (q + 1)).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

variable (q) in
/-- The cycle on `Fin (q + 1)`. -/
def cyc : SimpleGraph (Fin (q + 1)) := SimpleGraph.fromRel fun u v => v = u + 1

theorem cyc_adj {u v : Fin (q + 1)} : (cyc q).Adj u v ↔ u ≠ v ∧ (v = u + 1 ∨ u = v + 1) := by
  simp [cyc]

theorem add_one_ne (hq : 1 ≤ q) (v : Fin (q + 1)) : v + 1 ≠ v := by
  intro h
  have := fin_val_add v 1
  rw [h, fin_val_one hq] at this
  have := v.2
  omega

theorem cyc_adj_add_one (hq : 1 ≤ q) (v : Fin (q + 1)) : (cyc q).Adj v (v + 1) :=
  cyc_adj.2 ⟨(add_one_ne hq v).symm, Or.inl rfl⟩

/-- The bags `{0, i, i + 1}` of the path decomposition. -/
def cycBag (i : Fin (q + 1)) : Finset (Fin (q + 1)) := {0, i, i + 1}

theorem natCard_edgeSet_pathGraph : Nat.card (pathGraph (q + 1)).edgeSet = q := by
  classical
  let f : Fin q → (pathGraph (q + 1)).edgeSet := fun i =>
    ⟨s(i.castSucc, i.succ), by simp [pathGraph_adj]⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => ?_, ?_⟩
    · have h' := congrArg Subtype.val h
      simp only [f, Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h'
      exact Fin.ext (by omega)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h u v =>
        rw [mem_edgeSet, pathGraph_adj] at he
        rcases he with h | h
        · refine ⟨⟨u.val, by omega⟩, Subtype.ext ?_⟩
          simp only [f, Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          exact Or.inl ⟨trivial, h⟩
        · refine ⟨⟨v.val, by omega⟩, Subtype.ext ?_⟩
          simp only [f, Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          exact Or.inr ⟨trivial, h⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

theorem isTree_pathGraph : (pathGraph (q + 1)).IsTree := by
  rw [isTree_iff_connected_and_card, natCard_edgeSet_pathGraph, Nat.card_fin]
  exact ⟨pathGraph_connected q, rfl⟩

/-- `tw(C_n) ≤ 2`. -/
theorem treewidthLE_cyc (hq : 1 ≤ q) : TreewidthLE (cyc q) 2 := by
  classical
  rw [treewidthLE_iff]
  refine ⟨Fin (q + 1), inferInstance, pathGraph (q + 1), cycBag,
    ⟨isTree_pathGraph, fun v => ⟨v, by simp [cycBag]⟩, ?_, ?_, fun i => ?_⟩⟩
  · intro u v h
    rcases (cyc_adj.1 h).2 with rfl | rfl
    · exact ⟨u, by simp [cycBag], by simp [cycBag]⟩
    · exact ⟨v, by simp [cycBag], by simp [cycBag]⟩
  · intro x
    by_cases hx : x = 0
    · subst hx
      rw [show {t : Fin (q + 1) | (0 : Fin (q + 1)) ∈ cycBag t} = Set.univ by
        ext t; simp [cycBag]]
      exact (induceUnivIso _).connected_iff.2 (pathGraph_connected q)
    · rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨x, by simp [cycBag]⟩, fun t => ?_⟩
      obtain ⟨t, ht⟩ := t
      simp only [cycBag, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | rfl | h
      · exact absurd h hx
      · exact Reachable.refl _
      · -- `t + 1 = x`, so `t` and `x` are adjacent in the path
        have hv := fin_val_add t 1
        rw [← h, fin_val_one hq] at hv
        have hx0 : x.val ≠ 0 := fun h0 => hx (Fin.ext h0)
        have htx : t.val + 1 = x.val := by have := t.2; have := x.2; omega
        refine Adj.reachable ?_
        simp [pathGraph_adj, htx]
  · exact (Finset.card_le_three).trans (by omega)

end WLTransfer

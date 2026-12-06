/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.RS.Realization
public import WLTransfer.RS.CycleCount
import Mathlib.Tactic.Abel

/-!
# A realization of `K_{2r-1}` by the cycle

Label the `r` slots of the vertex `v` of `C_n`, `n = 2r - 1`, by `v, v + 1, …, v + r - 1`. The label
`x` is carried by the arc of vertices `x - r + 1, …, x`, consecutive blocks share `r - 1` labels,
and any two labels lie within distance `r - 1` of each other one way round the cycle, so they share
a block. By the realization criterion the canonical expansion is `K_n`, and every edge carries
`r - 1` identifications (the realizing assignment in the proof of Proposition 5.23 of
arXiv:2611.05366v1, with the orientation reversed).
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist Relation Finset

variable {r q : ℕ}

/-- `(y - x).val + (x - y).val = n` for `x ≠ y`. -/
theorem val_sub_add_val_sub {x y : Fin (q + 1)} (h : x ≠ y) :
    (y - x).val + (x - y).val = q + 1 := by
  have h1 := fin_val_add x (y - x)
  have h2 := fin_val_add y (x - y)
  rw [add_sub_cancel] at h1 h2
  have hxy : x.val ≠ y.val := fun h' => h (Fin.ext h')
  have := (y - x).2
  have := (x - y).2
  omega

variable (hrq : r ≤ q)

/-- The slot labels of the cycle: slot `l` of `v` carries `v + l`. -/
def cycTup (v : Fin (q + 1)) (l : Fin r) : Fin (q + 1) := v + Fin.castLE (by omega) l

include hrq

theorem cycTup_injective (v : Fin (q + 1)) : Function.Injective (cycTup hrq v) :=
  fun _ _ h => Fin.castLE_injective _ (add_left_cancel h)

theorem castLE_succ (l : Fin r) (hl : l.val + 1 < r) :
    (Fin.castLE (by omega) ⟨l.val + 1, hl⟩ : Fin (q + 1)) = Fin.castLE (by omega) l + 1 := by
  apply Fin.ext
  rw [Fin.val_castLE, Fin.val_add, Fin.val_castLE, fin_val_one (by omega)]
  exact (Nat.mod_eq_of_lt (by have := l.2; omega)).symm

theorem cycTup_zero (hr : 0 < r) (v : Fin (q + 1)) : cycTup hrq v ⟨0, hr⟩ = v := by
  have : Fin.castLE (m := q + 1) (by omega) (⟨0, hr⟩ : Fin r) = 0 := Fin.ext (by simp)
  rw [cycTup, this, add_zero]

/-- Every carrier of `x` reaches the block `x`. -/
theorem reflTransGen_cyc_label (x : Fin (q + 1)) :
    ∀ (k : ℕ) (u : Fin (q + 1)) (l : Fin r), l.val = k → cycTup hrq u l = x →
      ReflTransGen (LabelAdj (cyc q) (cycTup hrq) x) u x := by
  intro k
  induction k with
  | zero =>
    intro u l hl hu
    have : Fin.castLE (m := q + 1) (by omega) l = 0 := Fin.ext (by simp [hl])
    rw [cycTup, this, add_zero] at hu
    rw [hu]
  | succ k ih =>
    intro u l hl hu
    have hk : k < r := by have := l.2; omega
    have hl' : (⟨k, hk⟩ : Fin r).val + 1 < r := by have := l.2; simp; omega
    have hcast : Fin.castLE (m := q + 1) (by omega) l =
        Fin.castLE (by omega) (⟨k, hk⟩ : Fin r) + 1 := by
      rw [← castLE_succ hrq _ hl']
      exact Fin.ext (by simp [hl])
    have hu' : cycTup hrq (u + 1) ⟨k, hk⟩ = x := by
      rw [← hu, cycTup, cycTup, hcast]
      abel
    refine ReflTransGen.head ⟨cyc_adj_add_one (by omega) u, ⟨l, hu⟩, ⟨⟨k, hk⟩, hu'⟩⟩
      (ih (u + 1) ⟨k, hk⟩ rfl hu')

theorem cyc_conn (x u w : Fin (q + 1)) (hu : ∃ i, cycTup hrq u i = x)
    (hw : ∃ j, cycTup hrq w j = x) : ReflTransGen (LabelAdj (cyc q) (cycTup hrq) x) u w := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hw
  refine (reflTransGen_cyc_label hrq x _ u i rfl hi).trans ?_
  have hrev : ∀ a b, ReflTransGen (LabelAdj (cyc q) (cycTup hrq) x) a b →
      ReflTransGen (LabelAdj (cyc q) (cycTup hrq) x) b a := by
    intro a b h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih => exact ReflTransGen.head ⟨hbc.1.symm, hbc.2.2, hbc.2.1⟩ ih
  exact hrev _ _ (reflTransGen_cyc_label hrq x _ w j rfl hj)

theorem cyc_cov (hqr : q + 1 = 2 * r - 1) (x y : Fin (q + 1)) (hxy : x ≠ y) :
    ∃ u i j, cycTup hrq u i = x ∧ cycTup hrq u j = y := by
  have hs := val_sub_add_val_sub hxy
  have hr0 : 0 < r := by omega
  by_cases hd : (y - x).val < r
  · refine ⟨x, ⟨0, hr0⟩, ⟨(y - x).val, hd⟩, ?_, ?_⟩
    · have : Fin.castLE (m := q + 1) (by omega) (⟨0, hr0⟩ : Fin r) = 0 := Fin.ext (by simp)
      rw [cycTup, this, add_zero]
    · have : Fin.castLE (m := q + 1) (by omega) (⟨(y - x).val, hd⟩ : Fin r) = y - x :=
        Fin.ext (by simp)
      rw [cycTup, this, add_sub_cancel]
  · have hd' : (x - y).val < r := by omega
    refine ⟨y, ⟨(x - y).val, hd'⟩, ⟨0, hr0⟩, ?_, ?_⟩
    · have : Fin.castLE (m := q + 1) (by omega) (⟨(x - y).val, hd'⟩ : Fin r) = x - y :=
        Fin.ext (by simp)
      rw [cycTup, this, add_sub_cancel]
    · have : Fin.castLE (m := q + 1) (by omega) (⟨0, hr0⟩ : Fin r) = 0 := Fin.ext (by simp)
      rw [cycTup, this, add_zero]

/-- The canonical expansion of the cycle is `K_n`. -/
noncomputable def cycIsoTop (hqr : q + 1 = 2 * r - 1) :
    gexGraph (cyc q) (canonAssign (cyc q) (cycTup hrq)) ≃g (⊤ : SimpleGraph (Fin (q + 1))) :=
  canonIsoTop (cycTup_injective hrq) (cyc_conn hrq) (fun x => ⟨x, ⟨0, by omega⟩, by
    have : Fin.castLE (m := q + 1) (by omega) (⟨0, by omega⟩ : Fin r) = 0 := Fin.ext (by simp)
    rw [cycTup, this, add_zero]⟩) (cyc_cov hrq hqr)

theorem gexLoopless_cyc : GexLoopless (cyc q) (canonAssign (cyc q) (cycTup hrq)) :=
  gexLoopless_canonAssign (cycTup_injective hrq)

/-- Consecutive blocks share all labels but one. -/
theorem image_inter_image (v : Fin (q + 1)) :
    univ.image (cycTup hrq v) ∩ univ.image (cycTup hrq (v + 1)) =
      (univ.image (cycTup hrq v)).erase v := by
  ext x
  simp only [mem_inter, mem_image, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨fun hxv => ?_, a, ha⟩
    rw [hxv, cycTup, add_assoc] at hb
    have h0 : 1 + Fin.castLE (m := q + 1) (by omega) b = 0 := by
      have := congrArg (· - v) hb
      simpa using this
    have := fin_val_add 1 (Fin.castLE (m := q + 1) (by omega) b)
    rw [h0, fin_val_one (by have := b.2; omega)] at this
    simp only [Fin.val_castLE, Fin.val_zero] at this
    have := b.2
    omega
  · rintro ⟨hxv, a, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    have ha0 : a.val ≠ 0 := fun h => hxv (by
      have : Fin.castLE (m := q + 1) (by omega) a = 0 := Fin.ext (by simp [h])
      rw [cycTup, this, add_zero])
    have hk : a.val - 1 < r := by omega
    refine ⟨⟨a.val - 1, hk⟩, ?_⟩
    have hcast : Fin.castLE (m := q + 1) (by omega) a =
        Fin.castLE (by omega) (⟨a.val - 1, hk⟩ : Fin r) + 1 := by
      have ha2 := a.2
      rw [← castLE_succ hrq _ (by show a.val - 1 + 1 < r; omega)]
      exact Fin.ext (by simp; omega)
    rw [cycTup, cycTup, hcast]
    abel

/-- Every edge of the canonical assignment carries `r - 1` identifications. -/
theorem card_canonAssign_cyc (hr : 0 < r) (e : OEdge (cyc q)) :
    (canonAssign (cyc q) (cycTup hrq) e).card = r - 1 := by
  have hcard : ∀ v, (univ.image (cycTup hrq v)).card = r := fun v => by
    rw [card_image_of_injective _ (cycTup_injective hrq v), card_univ, Fintype.card_fin]
  have hmem : ∀ v, v ∈ univ.image (cycTup hrq v) := fun v =>
    mem_image.2 ⟨⟨0, hr⟩, mem_univ _, cycTup_zero hrq hr v⟩
  rw [canonAssign, card_coinc (cycTup_injective hrq _) (cycTup_injective hrq _)]
  rcases low_ends e with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b, image_inter_image hrq, card_erase_of_mem (hmem _), hcard]
  · rw [a, b, inter_comm, image_inter_image hrq, card_erase_of_mem (hmem _), hcard]

end WLTransfer

/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.RS.Alpha
public import WLTransfer.RS.CycleArc
public import WLTransfer.RS.CycleRealizer
public import WLTransfer.RS.LowerBound
public import WLTransfer.RS.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Item 3 of Theorem 1.5: `τ_{r,S}(k) ≥ 2r - 2` for `k ≥ 2`

Take the cycle `C_n`, `n = 2r - 1`, of treewidth `2`. Every realization `g` of `K_n` has
`∑_e |g e| = (r - 1) n` identifications (`CycleArc.lean`), so under the sign condition (†) every
nonzero term `∏_e α_{|g e|}` of the coefficient of `K_n` has sign `(-1)^r`. The realization of
`CycleRealizer.lean` has `|g e| = r - 1` on every edge and a nonzero term, since `α_{r-1} ≠ 0`.
So the coefficient is nonzero, and the witness lemma gives `H₁ ≡_{WL(2r-3)} H₂` with
`Λ_{r,S}(H₁) ≢_{WL(k)} Λ_{r,S}(H₂)` (Proposition 5.23 and Corollary 5.24 of arXiv:2611.05366v1).
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist Finset

/-- A loopless assignment identifies at most `r` pairs along an edge. -/
theorem card_le_of_gexLoopless {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V} {r : ℕ}
    {g : OEdge G → Finset (Fin r × Fin r)} (hL : GexLoopless G g) (e : OEdge G) :
    (g e).card ≤ r := by
  calc (g e).card ≤ (univ : Finset (Fin r)).card := by
        refine card_le_card_of_injOn (fun p => p.1) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
        intro p hp p' hp' h
        have h1 : Quot.mk (gexRel G g) (e.1.1, p.1) = Quot.mk _ (e.1.2, p.2) :=
          Quot.sound ⟨e, mem_coe.1 hp, rfl, rfl⟩
        have h2 : Quot.mk (gexRel G g) (e.1.1, p'.1) = Quot.mk _ (e.1.2, p'.2) :=
          Quot.sound ⟨e, mem_coe.1 hp', rfl, rfl⟩
        have h' : p.1 = p'.1 := h
        rw [h'] at h1
        refine Prod.ext h' ?_
        by_contra hne
        exact hL e.1.2 _ _ hne (h1.symm.trans h2)
    _ = r := by simp

/-- The sign of a product of coefficients with `(r - 1) n` identifications in total. -/
theorem sign_prod {ι : Type*} [Fintype ι] (t : ι → ℕ) (α : ℕ → ℤ) {r n : ℕ} (hr : 2 ≤ r)
    (hn : n = 2 * r - 1) (hcard : Fintype.card ι = n) (hsum : ∑ i, t i = (r - 1) * n)
    (ht : ∀ i, t i ≤ r) (hα0 : α 0 = 0) (hsign : ∀ s, 1 ≤ s → s ≤ r → 0 ≤ (-1) ^ (s - 1) * α s) :
    0 ≤ (-1) ^ r * ∏ i, α (t i) ∧ ((∀ i, α (t i) ≠ 0) → 0 < (-1) ^ r * ∏ i, α (t i)) := by
  by_cases hz : ∀ i, α (t i) ≠ 0
  · have ht1 : ∀ i, 1 ≤ t i := fun i => by
      by_contra h
      exact hz i (by rw [show t i = 0 by omega, hα0])
    have hpos : ∀ i ∈ (univ : Finset ι), 0 < (-1 : ℤ) ^ (t i - 1) * α (t i) := fun i _ =>
      lt_of_le_of_ne (hsign _ (ht1 i) (ht i))
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hz i)).symm
    have hP := prod_pos hpos
    rw [prod_mul_distrib, prod_pow_eq_pow_sum] at hP
    set m := ∑ i, (t i - 1) with hm
    have hmn : m + n = (r - 1) * n := by
      rw [← hsum, ← hcard, ← card_univ, card_eq_sum_ones, hm, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by have := ht1 i; omega
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    have hn' : n = 2 * s + 3 := by omega
    subst hn'
    have hm' : m = s * (2 * s + 3) := by
      rw [show s + 2 - 1 = s + 1 by omega] at hmn
      nlinarith
    have heven : Even (s + 2 + m) := ⟨(s + 1) ^ 2, by rw [hm']; ring⟩
    have hmm : ((-1 : ℤ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    have key : (-1 : ℤ) ^ (s + 2) * ∏ i, α (t i) =
        (-1) ^ (s + 2 + m) * ((-1) ^ m * ∏ i, α (t i)) := by
      rw [pow_add (-1 : ℤ) (s + 2) m,
        show ((-1 : ℤ) ^ (s + 2) * (-1) ^ m) * ((-1) ^ m * ∏ i, α (t i)) =
        (-1) ^ (s + 2) * ((-1) ^ m * (-1) ^ m) * ∏ i, α (t i) by ring, hmm, mul_one]
    rw [key, heven.neg_one_pow, one_mul]
    exact ⟨hP.le, fun _ => hP⟩
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    rw [prod_eq_zero (mem_univ i) hi, mul_zero]
    exact ⟨le_refl 0, fun h => absurd hi (h i)⟩

theorem rsAlpha_zero {S : Finset ℕ} (hS₀ : 0 ∉ S) : rsAlpha S 0 = 0 := by
  unfold rsAlpha
  refine sum_eq_zero fun s hs => ?_
  rw [mem_filter] at hs
  exact absurd (show s = 0 by omega ▸ hs.1) hS₀

open scoped Classical in
/-- The cycle has `n` oriented edges. -/
theorem card_oEdge_cyc {q : ℕ} (hq : 2 ≤ q) : Fintype.card (OEdge (cyc q)) = q + 1 := by
  have hsurj : Function.Surjective (low (q := q)) := by
    intro v
    have hadj := cyc_adj_add_one (by omega) v
    by_cases h : v < v + 1
    · refine ⟨⟨(v, v + 1), h, hadj⟩, ?_⟩
      simp [low]
    · have h' : v + 1 < v := lt_of_le_of_ne (not_lt.1 h) (add_one_ne (by omega) v)
      refine ⟨⟨(v + 1, v), h', hadj.symm⟩, ?_⟩
      have hne : v ≠ v + 1 + 1 := by
        intro hv
        rw [add_assoc, eq_comm, add_eq_left] at hv
        have := fin_val_add (1 : Fin (q + 1)) 1
        rw [hv, fin_val_one (by omega)] at this
        simp at this
        omega
      simp [low, hne]
  rw [Fintype.card_congr (Equiv.ofBijective _ ⟨fun _ _ h => eq_of_low_eq h, hsurj⟩),
    Fintype.card_fin]

/-- The coefficient of `K_{2r-1}` in the expansion of the cycle is nonzero (Proposition 5.23). -/
theorem coeffTop_cyc_ne_zero {r q : ℕ} (hr : 3 ≤ r) (hqr : q + 1 = 2 * r - 1) {S : Finset ℕ}
    (hS₀ : 0 ∉ S) (hsign : ∀ t ∈ Icc 1 r, 0 ≤ (-1 : ℤ) ^ (t - 1) * rsAlpha S t)
    (hα : rsAlpha S (r - 1) ≠ 0) : coeffTop (cyc q) r S (q + 1) ≠ 0 := by
  classical
  have hrq : r ≤ q := by omega
  have hsign' : ∀ s, 1 ≤ s → s ≤ r → 0 ≤ (-1 : ℤ) ^ (s - 1) * rsAlpha S s :=
    fun s h1 h2 => hsign s (mem_Icc.2 ⟨h1, h2⟩)
  have hcard := card_oEdge_cyc (q := q) (by omega)
  -- every term has sign `(-1)^r`
  have hterm : ∀ g : OEdge (cyc q) → Finset (Fin r × Fin r), GexLoopless (cyc q) g →
      (gexGraph (cyc q) g ≃g (⊤ : SimpleGraph (Fin (q + 1)))) →
      0 ≤ (-1) ^ r * ∏ e, moebius (indS S) (g e) ∧
        ((∀ e, rsAlpha S (g e).card ≠ 0) → 0 < (-1) ^ r * ∏ e, moebius (indS S) (g e)) := by
    intro g hL φ
    simp_rw [moebius_indS]
    exact sign_prod (fun e => (g e).card) (rsAlpha S) (by omega) (by omega) hcard
      (sum_card_eq hL φ (by omega) hqr) (card_le_of_gexLoopless hL) (rsAlpha_zero hS₀) hsign'
  have hL₀ := gexLoopless_cyc hrq
  have φ₀ := cycIsoTop hrq hqr
  have hpos := (hterm _ hL₀ φ₀).2 fun e => by rw [card_canonAssign_cyc hrq (by omega)]; exact hα
  intro hc
  unfold coeffTop at hc
  have hsum : (-1 : ℤ) ^ r * ∑ g ∈ (univ : Finset (OEdge (cyc q) → Finset (Fin r × Fin r))).filter
      (fun g => GexLoopless (cyc q) g ∧ Nonempty (gexGraph (cyc q) g ≃g
        (⊤ : SimpleGraph (Fin (q + 1))))), ∏ e, moebius (indS S) (g e) = 0 := by
    rw [hc, mul_zero]
  rw [mul_sum] at hsum
  have hle := single_le_sum (f := fun g : OEdge (cyc q) → Finset (Fin r × Fin r) =>
      (-1 : ℤ) ^ r * ∏ e, moebius (indS S) (g e))
    (s := (univ : Finset (OEdge (cyc q) → Finset (Fin r × Fin r))).filter
      (fun g => GexLoopless (cyc q) g ∧ Nonempty (gexGraph (cyc q) g ≃g
        (⊤ : SimpleGraph (Fin (q + 1))))))
    (fun g hg => by
      obtain ⟨hL, ⟨φ⟩⟩ := (mem_filter.1 hg).2
      exact (hterm g hL φ).1)
    (mem_filter.2 ⟨mem_univ _, hL₀, ⟨φ₀⟩⟩)
  linarith

/-- Theorem 1.5, item 3. -/
theorem two_mul_sub_two_mem_lowerBounds_wlTransfer_rsLineGraph' (r : ℕ) (hr : 3 ≤ r)
    (S : Finset ℕ) (_hS₁ : 1 ∈ S) (hS : S ⊆ Finset.Icc 1 (r - 1))
    (hsign : ∀ t ∈ Finset.Icc 1 r,
      0 ≤ (-1 : ℤ) ^ (t - 1) * ∑ s ∈ S with s ≤ t, (-1 : ℤ) ^ (t - s) * (t.choose s : ℤ))
    (hα : ∑ s ∈ S with s ≤ r - 1, (-1 : ℤ) ^ (r - 1 - s) * ((r - 1).choose s : ℤ) ≠ 0)
    (k : ℕ) (hk₂ : 2 ≤ k) (_hkr : k ≤ r - 1) :
    2 * r - 2 ∈ lowerBounds {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} := by
  have hS₀ : 0 ∉ S := fun h => by simpa using hS h
  have hrS : r ∉ S := fun h => by have := Finset.mem_Icc.1 (hS h); omega
  rintro t ⟨-, htr⟩
  by_contra hlt
  have htw : TreewidthLE (cyc (2 * r - 2)) k := (treewidthLE_cyc (by omega)).mono hk₂
  obtain ⟨n₁, n₂, H₁, H₂, hH, hne⟩ :=
    exists_not_wlEquiv_rsLineGraph_of_coeffTop_ne_zero (t := 2 * r - 3) (N := 2 * r - 2 + 1) hrS
      _ htw (by omega) (coeffTop_cyc_ne_zero hr (by omega) hS₀ hsign hα)
  exact hne (htr n₁ n₂ H₁ H₂ (hH.mono (by omega)))

end WLTransfer

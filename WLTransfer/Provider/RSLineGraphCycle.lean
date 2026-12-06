/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.WLEquiv
public import WLTransfer.Frozen.RSLineGraph
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import WLTransfer.RS.Cycle

/-!
# Proof of `WLTransfer.two_mul_sub_two_mem_lowerBounds_wlTransfer_rsLineGraph`

This module proves `WLTransfer.two_mul_sub_two_mem_lowerBounds_wlTransfer_rsLineGraph`.
It is stated in `WLTransfer/Frozen/RSLineGraphCycle.lean`.
-/

public section

namespace WLTransfer.Provider

open HomIndist in
/-- The proof of `WLTransfer.two_mul_sub_two_mem_lowerBounds_wlTransfer_rsLineGraph`. -/
theorem two_mul_sub_two_mem_lowerBounds_wlTransfer_rsLineGraph (r : ℕ) (hr : 3 ≤ r) (S : Finset ℕ)
    (hS₁ : 1 ∈ S) (hS : S ⊆ Finset.Icc 1 (r - 1))
    (hsign : ∀ t ∈ Finset.Icc 1 r,
      0 ≤ (-1 : ℤ) ^ (t - 1) * ∑ s ∈ S with s ≤ t, (-1 : ℤ) ^ (t - s) * (t.choose s : ℤ))
    (hα : ∑ s ∈ S with s ≤ r - 1, (-1 : ℤ) ^ (r - 1 - s) * ((r - 1).choose s : ℤ) ≠ 0)
    (k : ℕ) (hk₂ : 2 ≤ k) (hkr : k ≤ r - 1) :
    2 * r - 2 ∈ lowerBounds {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} :=
  WLTransfer.two_mul_sub_two_mem_lowerBounds_wlTransfer_rsLineGraph' r hr S hS₁ hS hsign hα k hk₂ hkr

end WLTransfer.Provider

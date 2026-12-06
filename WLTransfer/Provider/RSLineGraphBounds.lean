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
import WLTransfer.RS.Bounds

/-!
# Proof of `WLTransfer.wlTransfer_rsLineGraph_bounds`

This module proves `WLTransfer.wlTransfer_rsLineGraph_bounds`.
It is stated in `WLTransfer/Frozen/RSLineGraphBounds.lean`.
-/

public section

namespace WLTransfer.Provider

open HomIndist in
/-- The proof of `WLTransfer.wlTransfer_rsLineGraph_bounds`. -/
theorem wlTransfer_rsLineGraph_bounds (r : ℕ) (hr : 2 ≤ r) (S : Finset ℕ) (hS : S ⊆ Finset.range r) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv 1 (rsLineGraph r S H₁) (rsLineGraph r S H₂)} (r - 1) ∧
    ∀ k : ℕ, 1 ≤ k →
      r * k + r - 1 ∈ {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} ∧
      r - 1 ∈ lowerBounds {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} :=
  WLTransfer.wlTransfer_rsLineGraph_bounds' r hr S hS

end WLTransfer.Provider

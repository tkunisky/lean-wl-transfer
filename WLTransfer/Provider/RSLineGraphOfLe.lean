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
import WLTransfer.RS.OfLe

/-!
# Proof of `WLTransfer.isLeast_wlTransfer_rsLineGraph_of_le`

This module proves `WLTransfer.isLeast_wlTransfer_rsLineGraph_of_le`.
It is stated in `WLTransfer/Frozen/RSLineGraphOfLe.lean`.
-/

public section

namespace WLTransfer.Provider

open HomIndist in
/-- The proof of `WLTransfer.isLeast_wlTransfer_rsLineGraph_of_le`. -/
theorem isLeast_wlTransfer_rsLineGraph_of_le (r : ℕ) (hr : 2 ≤ r) (S : Finset ℕ) (hS₁ : 1 ∈ S)
    (hS : S ⊆ Finset.Icc 1 (r - 1)) (k : ℕ) (hk : r ≤ k) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} (r * k + r - 1) :=
  WLTransfer.isLeast_wlTransfer_rsLineGraph_of_le' r hr S hS₁ hS k hk

end WLTransfer.Provider

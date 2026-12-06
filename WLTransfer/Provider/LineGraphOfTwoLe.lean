/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.WLEquiv
public import HomIndist.Frozen.Neuen
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Order.Bounds.Defs
public import WLTransfer.LowerBound.Main

/-!
# Proof of `WLTransfer.isLeast_wlTransfer_lineGraph_of_two_le`

This module proves `WLTransfer.isLeast_wlTransfer_lineGraph_of_two_le`, which is stated in
`WLTransfer/Frozen/LineGraphOfTwoLe.lean`.
It applies the conditional version `WLTransfer.isLeast_wlTransfer_lineGraph_of_two_le_of_neuen`
(`WLTransfer/LowerBound/Main.lean`) to Neuen's theorem
`HomIndist.exists_wlEquiv_homCount_ne_of_not_treewidthLE`.
-/

public section

namespace WLTransfer.Provider

open HomIndist

/-- Theorem 1.3, case `k ≥ 2`: `τ_L(k) = 2k + 1`. -/
theorem isLeast_wlTransfer_lineGraph_of_two_le (k : ℕ) (hk : 2 ≤ k) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k H₁.lineGraph H₂.lineGraph} (2 * k + 1) :=
  isLeast_wlTransfer_lineGraph_of_two_le_of_neuen
    exists_wlEquiv_homCount_ne_of_not_treewidthLE k hk

end WLTransfer.Provider

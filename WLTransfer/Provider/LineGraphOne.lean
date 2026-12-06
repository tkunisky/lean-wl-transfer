/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.WLEquiv
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Order.Bounds.Defs
public import WLTransfer.LineGraph.Iso

/-!
# Proof of `WLTransfer.isLeast_wlTransfer_lineGraph_one`

This module proves `WLTransfer.isLeast_wlTransfer_lineGraph_one`, which is stated in
`WLTransfer/Frozen/LineGraphOne.lean`.
-/

public section

namespace WLTransfer.Provider

open HomIndist

/-- Theorem 1.3, case `k = 1`: `τ_L(1) = 1`. The transfer at `t = 1` is Corollary 4.18
(`wlEquiv_lineGraph_one`), and `1` is the least admissible `t`. -/
theorem isLeast_wlTransfer_lineGraph_one :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv 1 H₁.lineGraph H₂.lineGraph} 1 :=
  ⟨⟨le_refl 1, fun _ _ _ _ h => wlEquiv_lineGraph_one h⟩, fun _ ht => ht.1⟩

end WLTransfer.Provider

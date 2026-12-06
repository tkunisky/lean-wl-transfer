/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.WLEquiv
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Order.Bounds.Defs
import WLTransfer.Provider.LineGraphOfTwoLe

/-!
# Theorem 1.3, case `k ≥ 2`: transfer of WL equivalence through the line graph

The authors approved this statement, after two independent audits against the paper, before its
proof was accepted. The proof is in the module of the same name under `Provider/`.

Source: arXiv:2611.05366v1, Theorem 1.3, case `k ≥ 2`.
Theorem 1.3 is stated as two declarations, for `k = 1` and for `k ≥ 2`.
-/

public section

namespace WLTransfer

open HomIndist in
/-- Theorem 1.3 of arXiv:2611.05366v1, case `k ≥ 2`: `τ_L(k) = 2k + 1`, i.e. `2k + 1` is the least
`t ≥ 1` (the range of Definition 1.2) such that `H₁ ≡_{WL(t)} H₂` implies `L(H₁) ≡_{WL(k)} L(H₂)`
for all graphs `H₁`, `H₂`. -/
theorem isLeast_wlTransfer_lineGraph_of_two_le (k : ℕ) (hk : 2 ≤ k) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k H₁.lineGraph H₂.lineGraph} (2 * k + 1) :=
  by exact WLTransfer.Provider.isLeast_wlTransfer_lineGraph_of_two_le k hk

end WLTransfer

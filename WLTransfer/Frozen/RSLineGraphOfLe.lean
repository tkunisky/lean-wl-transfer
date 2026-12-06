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
import WLTransfer.Provider.RSLineGraphOfLe

/-!
# Theorem 1.5, item 2: `τ_{r,S}(k) = rk + r - 1` for `k ≥ r`

The authors approved this statement, after two independent audits against the paper, before its
proof was accepted. The proof is in the module of the same name under `Provider/`.

Source: arXiv:2611.05366v1, Theorem 1.5, item 2.
The three items of Theorem 1.5 are stated as separate declarations.
-/

public section

namespace WLTransfer

open HomIndist in
/-- Theorem 1.5 of arXiv:2611.05366v1, item 2. Fix `r ≥ 2` and `S` with
`{1} ⊆ S ⊆ {1, …, r - 1}`. For `k ≥ r`, `τ_{r,S}(k) = rk + r - 1`, i.e. `rk + r - 1` is the least
`t ≥ 1` (the range of Definition 1.2) such that `H₁ ≡_{WL(t)} H₂` implies
`Λ_{r,S}(H₁) ≡_{WL(k)} Λ_{r,S}(H₂)` for all graphs `H₁`, `H₂`. -/
theorem isLeast_wlTransfer_rsLineGraph_of_le (r : ℕ) (hr : 2 ≤ r) (S : Finset ℕ) (hS₁ : 1 ∈ S)
    (hS : S ⊆ Finset.Icc 1 (r - 1)) (k : ℕ) (hk : r ≤ k) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} (r * k + r - 1) :=
  by exact WLTransfer.Provider.isLeast_wlTransfer_rsLineGraph_of_le r hr S hS₁ hS k hk

end WLTransfer

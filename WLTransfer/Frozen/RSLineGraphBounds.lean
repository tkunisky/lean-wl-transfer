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
import WLTransfer.Provider.RSLineGraphBounds

/-!
# Theorem 1.5, item 1: bounds for the `(r,S)`-line graph

The authors approved this statement, after two independent audits against the paper, before its
proof was accepted. The proof is in the module of the same name under `Provider/`.

Source: arXiv:2611.05366v1, Theorem 1.5, item 1.
The three items of Theorem 1.5 are stated as separate declarations.
-/

public section

namespace WLTransfer

open HomIndist in
/-- Theorem 1.5 of arXiv:2611.05366v1, item 1. Fix `r ≥ 2` and `S ⊆ {0, …, r - 1}`, and let
`τ_{r,S}(k)` be the least `t ≥ 1` (the range of Definition 1.2) such that `H₁ ≡_{WL(t)} H₂` implies
`Λ_{r,S}(H₁) ≡_{WL(k)} Λ_{r,S}(H₂)` for all graphs `H₁`, `H₂`. Then `τ_{r,S}(1) = r - 1`, and
`r - 1 ≤ τ_{r,S}(k) ≤ rk + r - 1` for every `k ≥ 1`. The upper bound is stated as `rk + r - 1` itself
working, which implies `τ_{r,S}(k) ≤ rk + r - 1`. -/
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
  by exact WLTransfer.Provider.wlTransfer_rsLineGraph_bounds r hr S hS

end WLTransfer

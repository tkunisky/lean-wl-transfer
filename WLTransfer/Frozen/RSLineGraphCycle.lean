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
import WLTransfer.Provider.RSLineGraphCycle

/-!
# Theorem 1.5, item 3: `τ_{r,S}(k) ≥ 2r - 2` for `2 ≤ k ≤ r - 1`

The authors approved this statement, after two independent audits against the paper, before its
proof was accepted. The proof is in the module of the same name under `Provider/`.

Source: arXiv:2611.05366v1, Theorem 1.5, item 3.
The three items of Theorem 1.5 are stated as separate declarations.
-/

public section

namespace WLTransfer

open HomIndist in
/-- Theorem 1.5 of arXiv:2611.05366v1, item 3. Fix `r ≥ 3` and `S` with
`{1} ⊆ S ⊆ {1, …, r - 1}`, and let `α_t = ∑_{s ∈ S, s ≤ t} (-1)^(t-s) (t choose s)`. Assume the sign
condition (†): `(-1)^(t-1) α_t ≥ 0` for `1 ≤ t ≤ r`, and `α_{r-1} ≠ 0`. Then
`τ_{r,S}(k) ≥ 2r - 2` for `2 ≤ k ≤ r - 1`, i.e. `2r - 2` is a lower bound for every `t ≥ 1` (the
range of Definition 1.2) such that `H₁ ≡_{WL(t)} H₂` implies `Λ_{r,S}(H₁) ≡_{WL(k)} Λ_{r,S}(H₂)` for
all graphs `H₁`, `H₂`. -/
theorem two_mul_sub_two_mem_lowerBounds_wlTransfer_rsLineGraph (r : ℕ) (hr : 3 ≤ r) (S : Finset ℕ)
    (hS₁ : 1 ∈ S) (hS : S ⊆ Finset.Icc 1 (r - 1))
    (hsign : ∀ t ∈ Finset.Icc 1 r,
      0 ≤ (-1 : ℤ) ^ (t - 1) * ∑ s ∈ S with s ≤ t, (-1 : ℤ) ^ (t - s) * (t.choose s : ℤ))
    (hα : ∑ s ∈ S with s ≤ r - 1, (-1 : ℤ) ^ (r - 1 - s) * ((r - 1).choose s : ℤ) ≠ 0)
    (k : ℕ) (hk₂ : 2 ≤ k) (hkr : k ≤ r - 1) :
    2 * r - 2 ∈ lowerBounds {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} :=
  by exact WLTransfer.Provider.two_mul_sub_two_mem_lowerBounds_wlTransfer_rsLineGraph r hr S hS₁ hS hsign hα k hk₂ hkr

end WLTransfer

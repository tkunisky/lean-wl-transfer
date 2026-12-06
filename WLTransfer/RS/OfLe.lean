/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.RS.Bounds
public import WLTransfer.RS.WitnessCoeff

/-!
# Item 2 of Theorem 1.5: `τ_{r,S}(k) = rk + r - 1` for `k ≥ r`

The upper bound is item 1. For the lower bound take the witness graph `G*` with `m = k + 1`
partition cliques: `tw(G*) ≤ k` because `m ≥ r + 1`, and the coefficient of `K_n`, `n = r(k+1)`, in
its expansion is at least `1`. Since `tw(K_n) = rk + r - 1`, the witness lemma gives
`H₁ ≡_{WL(rk+r-2)} H₂` with `Λ_{r,S}(H₁) ≢_{WL(k)} Λ_{r,S}(H₂)` (Corollary 5.15 of
arXiv:2611.05366v1).
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist

/-- Theorem 1.5, item 2. -/
theorem isLeast_wlTransfer_rsLineGraph_of_le' (r : ℕ) (hr : 2 ≤ r) (S : Finset ℕ) (hS₁ : 1 ∈ S)
    (hS : S ⊆ Finset.Icc 1 (r - 1)) (k : ℕ) (hk : r ≤ k) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} (r * k + r - 1) := by
  have hSr : S ⊆ Finset.range r := fun s hs => by
    have := Finset.mem_Icc.1 (hS hs)
    exact Finset.mem_range.2 (by omega)
  have hS₀ : 0 ∉ S := fun h => by simpa using hS h
  have hrS : r ∉ S := fun h => by simpa using hSr h
  refine ⟨((wlTransfer_rsLineGraph_bounds' r hr S hSr).2 k (by omega)).1, ?_⟩
  rintro t ⟨-, htr⟩
  by_contra hlt
  have htw : TreewidthLE (rsWitness r (k + 1)) k := by
    simpa using treewidthLE_rsWitness (r := r) (m := k + 1) (by omega)
  have hc := one_le_coeffTop_rsWitness (r := r) (m := k + 1) hr (by omega) hS₁ hS₀
  obtain ⟨n₁, n₂, H₁, H₂, hH, hne⟩ :=
    exists_not_wlEquiv_rsLineGraph_of_coeffTop_ne_zero (t := r * k + r - 2) (N := (k + 1) * r) hrS _
      htw
      (by rw [Nat.succ_mul, Nat.mul_comm]; omega) (by omega)
  exact hne (htr n₁ n₂ H₁ H₂ (hH.mono (by omega)))

end WLTransfer

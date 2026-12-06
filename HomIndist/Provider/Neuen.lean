/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.WLEquiv
public import HomIndist.Closedness.Treewidth

/-!
# Proof of `HomIndist.exists_wlEquiv_homCount_ne_of_not_treewidthLE`

This module proves `HomIndist.exists_wlEquiv_homCount_ne_of_not_treewidthLE`, which is stated in
`HomIndist/Frozen/Neuen.lean`. The proof combines the CFI construction over `F` itself with the
treewidth duality theorem; see `HomIndist.Closedness.Treewidth`.
-/

public section

namespace HomIndist.Provider

/-- Neuen's theorem (arXiv:2304.07011v2, Theorem 1.2): for every `k ≥ 1` the class of graphs of
treewidth at most `k` is homomorphism-distinguishing closed. The hypothesis `1 ≤ k` is not needed. -/
theorem exists_wlEquiv_homCount_ne_of_not_treewidthLE (k : ℕ) (_hk : 1 ≤ k) (m : ℕ)
    (F : SimpleGraph (Fin m)) (hF : ¬ TreewidthLE F k) :
    ∃ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
      WLEquiv k H₁ H₂ ∧ homCount F H₁ ≠ homCount F H₂ :=
  exists_wlEquiv_homCount_ne_of_not_treewidthLE' F hF

end HomIndist.Provider

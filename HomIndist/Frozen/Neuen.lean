/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.WLEquiv
import HomIndist.Provider.Neuen

/-!
# Neuen's theorem: bounded treewidth is homomorphism-distinguishing closed

The authors approved this statement, after two independent audits against the paper, before its
proof was accepted. The proof is in the module of the same name under `Provider/`.

Source: D. Neuen, arXiv:2304.07011v2, Theorem 1.2 (= STACS 2024, Theorem 2), as cited in
arXiv:2611.05366v1, Theorem 2.7, first sentence. It is proved here in full, from the CFI
construction and the treewidth duality theorem (`HomIndist.Closedness.Treewidth`).
-/

public section

namespace HomIndist

/-- Neuen's theorem (arXiv:2304.07011v2, Theorem 1.2 = STACS 2024, Theorem 2; arXiv:2611.05366v1,
Theorem 2.7, first sentence): for every `k ≥ 1` the class of graphs of treewidth at most `k` is
homomorphism-distinguishing closed. -/
theorem exists_wlEquiv_homCount_ne_of_not_treewidthLE (k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (F : SimpleGraph (Fin m)) (hF : ¬ TreewidthLE F k) :
    ∃ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
      WLEquiv k H₁ H₂ ∧ homCount F H₁ ≠ homCount F H₂ :=
  by exact HomIndist.Provider.exists_wlEquiv_homCount_ne_of_not_treewidthLE k hk m F hF

end HomIndist

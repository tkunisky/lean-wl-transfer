/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.Bounds.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Challenge: the main results of arXiv:2611.05366v1

D. Kunisky and H. Sawczuk, *Transfer of Weisfeiler–Leman equivalence under graph operations*
(arXiv:2611.05366v1): Theorem 1.3 in two cases, the three items of Theorem 1.5, and Neuen's theorem
(arXiv:2304.07011v2, Theorem 1.2), which the paper uses as Theorem 2.7. The theorems are:

- `exists_wlEquiv_homCount_ne_of_not_treewidthLE`
- `isLeast_wlTransfer_lineGraph_one`
- `isLeast_wlTransfer_lineGraph_of_two_le`
- `wlTransfer_rsLineGraph_bounds`
- `isLeast_wlTransfer_rsLineGraph_of_le`
- `two_mul_sub_two_mem_lowerBounds_wlTransfer_rsLineGraph`

Every definition the statements use beyond Mathlib is given below, in the namespace
`WLTransfer.Challenge`, with the text of the library's definition of the same name. Every proof is
`sorry`. `Solution.lean` proves the same statements from the library, and leanprover/comparator
checks that the two agree, definitions included. This file is generated from the library by
`scripts/build_challenge.py`.
-/

/-! ## Definitions -/

@[expose] public section

namespace WLTransfer.Challenge

/-- `hom(G, H)`: the number of graph homomorphisms from the finite graph `G` to the finite graph
`H` (arXiv:2611.05366v1, Definition 1.2 and §2.3). -/
noncomputable def homCount {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) : ℕ :=
  Nat.card (G →g H)

/-- `tw(G) ≤ k` for a finite graph `G` (arXiv:2611.05366v1, Definition 2.4): `G` has a tree
decomposition, indexed by a finite tree `T` with bags `B t`, in which every bag has at most `k + 1`
vertices. -/
def TreewidthLE {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (B : ι → Finset V),
    T.IsTree ∧
    (∀ v, ∃ t, v ∈ B t) ∧
    (∀ u v, G.Adj u v → ∃ t, u ∈ B t ∧ v ∈ B t) ∧
    (∀ v, (T.induce {t | v ∈ B t}).Connected) ∧
    (∀ t, (B t).card ≤ k + 1)

/-- `H₁ ≡_{WL(k)} H₂` for finite graphs `H₁`, `H₂` (arXiv:2611.05366v1, Definition 1.2):
`hom(G, H₁) = hom(G, H₂)` for every graph `G` of treewidth at most `k`, where `G` ranges over simple
graphs on `[m]`, `m ≥ 0`. The source defines this only for `k ≥ 1`. -/
def WLEquiv (k : ℕ) {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (H₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph V₂) : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)), TreewidthLE G k → homCount G H₁ = homCount G H₂

/-- The `(r,S)`-line graph `Λ_{r,S}(H)` (arXiv:2611.05366v1, Definition 1.4): its vertices are the
`r`-cliques of `H`, and two cliques `P`, `Q` are adjacent when `|P ∩ Q| ∈ S`. The paper takes
`S ⊆ {0, …, r - 1}`, so that `P ≠ Q` for adjacent cliques; here `P ≠ Q` is part of the adjacency, so
that the graph is loopless for every `S`. -/
def rsLineGraph {W : Type*} (r : ℕ) (S : Finset ℕ) [DecidableEq W] (H : SimpleGraph W) :
    SimpleGraph {P : Finset W // H.IsNClique r P} where
  Adj P Q := P ≠ Q ∧ (P.1 ∩ Q.1).card ∈ S
  symm.symm P Q h := ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩
  loopless.irrefl P h := h.1 rfl

end WLTransfer.Challenge

end

/-! ## Theorems -/

public section

namespace WLTransfer.Challenge

/-- Neuen's theorem (arXiv:2304.07011v2, Theorem 1.2 = STACS 2024, Theorem 2; arXiv:2611.05366v1,
Theorem 2.7, first sentence): for every `k ≥ 1` the class of graphs of treewidth at most `k` is
homomorphism-distinguishing closed. -/
theorem exists_wlEquiv_homCount_ne_of_not_treewidthLE (k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (F : SimpleGraph (Fin m)) (hF : ¬ TreewidthLE F k) :
    ∃ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
      WLEquiv k H₁ H₂ ∧ homCount F H₁ ≠ homCount F H₂ :=
  sorry

/-- Theorem 1.3 of arXiv:2611.05366v1, case `k = 1`: `τ_L(1) = 1`, i.e. `1` is the least `t ≥ 1`
(the range of Definition 1.2) such that `H₁ ≡_{WL(t)} H₂` implies `L(H₁) ≡_{WL(1)} L(H₂)` for all
graphs `H₁`, `H₂`. -/
theorem isLeast_wlTransfer_lineGraph_one :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv 1 H₁.lineGraph H₂.lineGraph} 1 :=
  sorry

/-- Theorem 1.3 of arXiv:2611.05366v1, case `k ≥ 2`: `τ_L(k) = 2k + 1`, i.e. `2k + 1` is the least
`t ≥ 1` (the range of Definition 1.2) such that `H₁ ≡_{WL(t)} H₂` implies `L(H₁) ≡_{WL(k)} L(H₂)`
for all graphs `H₁`, `H₂`. -/
theorem isLeast_wlTransfer_lineGraph_of_two_le (k : ℕ) (hk : 2 ≤ k) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k H₁.lineGraph H₂.lineGraph} (2 * k + 1) :=
  sorry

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
  sorry

/-- Theorem 1.5 of arXiv:2611.05366v1, item 2. Fix `r ≥ 2` and `S` with
`{1} ⊆ S ⊆ {1, …, r - 1}`. For `k ≥ r`, `τ_{r,S}(k) = rk + r - 1`, i.e. `rk + r - 1` is the least
`t ≥ 1` (the range of Definition 1.2) such that `H₁ ≡_{WL(t)} H₂` implies
`Λ_{r,S}(H₁) ≡_{WL(k)} Λ_{r,S}(H₂)` for all graphs `H₁`, `H₂`. -/
theorem isLeast_wlTransfer_rsLineGraph_of_le (r : ℕ) (hr : 2 ≤ r) (S : Finset ℕ) (hS₁ : 1 ∈ S)
    (hS : S ⊆ Finset.Icc 1 (r - 1)) (k : ℕ) (hk : r ≤ k) :
    IsLeast {t : ℕ | 1 ≤ t ∧
      ∀ (n₁ n₂ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂)),
        WLEquiv t H₁ H₂ → WLEquiv k (rsLineGraph r S H₁) (rsLineGraph r S H₂)} (r * k + r - 1) :=
  sorry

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
  sorry

end WLTransfer.Challenge

end

/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.RS.CycleCount

/-!
# Arc packing for realizations of `K_{2r-1}` by the cycle

Let `g` realize `K_n`, `n = 2r - 1`, on the cycle `C_n` (Proposition 5.23 of arXiv:2611.05366v1).

* No class has the whole cycle as support. Otherwise let `j ≥ 1` classes have full support. The
  other `n - j` supports pairwise meet and each vertex lies in `r - j` of them. A smallest one, `A`,
  has at most two *boundary* vertices (with a cycle neighbour outside `A`): its identifications
  connect it with at least `|A| - 1` cycle edges. Every other support meets a boundary vertex, by
  minimality or by leaving `A` along a cycle edge. Counting gives `n - j - 1 ≤ 2 (r - j - 1)`,
  so `j ≤ 0`. (This is Lemma 5.22.)
* Hence every class has exactly `|supp z| - 1` identifications, and in total
  `∑_e |g e| = (r - 1) n`.
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist Relation Finset

variable {r q : ℕ} {g : OEdge (cyc q) → Finset (Fin r × Fin r)}

/-- A walk from inside `A` to outside `A` has a step leaving `A`. -/
theorem exists_exit {α : Type*} {R : α → α → Prop} {A : Finset α} {a b : α}
    (h : ReflTransGen R a b) (ha : a ∈ A) (hb : b ∉ A) : ∃ u w, R u w ∧ u ∈ A ∧ w ∉ A := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ A
    · exact ⟨c, d, hcd, hc, hb⟩
    · exact ih hc

variable (hL : GexLoopless (cyc q) g)
include hL

open scoped Classical

/-- At most one vertex of a support has its successor outside. -/
theorem card_ends_le_one (z : GexV (cyc q) g) :
    ((supp g z).filter fun v => v + 1 ∉ supp g z).card ≤ 1 := by
  have h1 := card_pairsOf_le hL z
  have h2 := card_supp_le (g := g) z
  have h3 := card_filter_add_card_filter_not (s := supp g z) (p := fun v => v + 1 ∈ supp g z)
  omega

/-- At most one vertex of a support has its predecessor outside. -/
theorem card_starts_le_one (z : GexV (cyc q) g) :
    ((supp g z).filter fun v => v - 1 ∉ supp g z).card ≤ 1 := by
  have hbij : ((supp g z).filter fun v => v - 1 ∈ supp g z).card =
      ((supp g z).filter fun v => v + 1 ∈ supp g z).card := by
    refine card_bij (fun v _ => v - 1) ?_ ?_ ?_
    · intro v hv
      rw [mem_filter] at hv ⊢
      exact ⟨hv.2, by rw [sub_add_cancel]; exact hv.1⟩
    · intro v _ v' _ h
      exact sub_left_injective h
    · intro w hw
      rw [mem_filter] at hw
      exact ⟨w + 1, mem_filter.2 ⟨hw.2, by rw [add_sub_cancel_right]; exact hw.1⟩,
        add_sub_cancel_right w 1⟩
  have h1 := card_pairsOf_le hL z
  have h2 := card_supp_le (g := g) z
  have h3 := card_filter_add_card_filter_not (s := supp g z) (p := fun v => v - 1 ∈ supp g z)
  omega

variable (φ : gexGraph (cyc q) g ≃g (⊤ : SimpleGraph (Fin (q + 1))))
include φ

omit hL in
/-- Two classes share a vertex of the cycle. -/
theorem exists_mem_supp_of_ne {z z' : GexV (cyc q) g} (h : z ≠ z') :
    ∃ v, v ∈ supp g z ∧ v ∈ supp g z' := by
  have hadj : (gexGraph (cyc q) g).Adj z z' :=
    φ.map_adj_iff.1 ((top_adj _ _).2 (φ.injective.ne h))
  simp only [gexGraph, fromRel_adj] at hadj
  rcases hadj.2 with ⟨u, i, j, -, hi, hj⟩ | ⟨u, i, j, -, hi, hj⟩
  · exact ⟨u, mem_supp.2 ⟨i, hi⟩, mem_supp.2 ⟨j, hj⟩⟩
  · exact ⟨u, mem_supp.2 ⟨j, hj⟩, mem_supp.2 ⟨i, hi⟩⟩

/-- No support is the whole cycle (arc packing, Lemma 5.22). -/
theorem supp_ne_univ (hr : 2 ≤ r) (hqr : q + 1 = 2 * r - 1) (z₀ : GexV (cyc q) g) :
    supp g z₀ ≠ univ := by
  intro hz₀
  have := Fintype.ofFinite (GexV (cyc q) g)
  have hcard : Fintype.card (GexV (cyc q) g) = q + 1 := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
  set Full := (univ : Finset (GexV (cyc q) g)).filter fun z => supp g z = univ with hFull
  set Prp := (univ : Finset (GexV (cyc q) g)).filter fun z => supp g z ≠ univ with hPrp
  have hsplit : Full.card + Prp.card = q + 1 := by
    rw [hFull, hPrp, card_filter_add_card_filter_not, card_univ, hcard]
  have hj : 1 ≤ Full.card := card_pos.2 ⟨z₀, by simp [hFull, hz₀]⟩
  -- each vertex lies in `r - j` proper supports
  have hper : ∀ v, Full.card + (Prp.filter fun z => v ∈ supp g z).card = r := by
    intro v
    have hr' := card_filter_mem_supp hL v
    have heq : (univ.filter fun z : GexV (cyc q) g => v ∈ supp g z) =
        Full ∪ Prp.filter fun z => v ∈ supp g z := by
      ext z
      simp only [hFull, hPrp, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        by_cases hz : supp g z = univ
        · exact Or.inl hz
        · exact Or.inr ⟨hz, h⟩
      · rintro (h | ⟨-, h⟩)
        · rw [h]; exact mem_univ v
        · exact h
    have hdisj : Disjoint Full (Prp.filter fun z => v ∈ supp g z) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [hFull, hPrp, mem_filter] at hz hz'
      exact hz'.1.2 hz.2
    rw [heq, card_union_of_disjoint hdisj] at hr'
    exact hr'
  have hPrpne : Prp.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hper 0
    rw [h, filter_empty, card_empty] at this
    rw [h, card_empty] at hsplit
    omega
  obtain ⟨zA, hzA, hmin⟩ := exists_min_image Prp (fun z => (supp g z).card) hPrpne
  set A := supp g zA with hA
  have hAne : A ≠ univ := (mem_filter.1 hzA).2
  set E := A.filter fun v => v + 1 ∉ A with hE
  set St := A.filter fun v => v - 1 ∉ A with hSt
  have hEne : E.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact hAne (eq_univ_of_add_one_mem (supp_nonempty zA) fun v hv => by
      by_contra h'
      exact h hv h')
  obtain ⟨e₀, he₀⟩ := hEne
  have hE1 : E.card ≤ 1 := card_ends_le_one hL zA
  have hSt1 : St.card ≤ 1 := card_starts_le_one hL zA
  have hbd : (E ∪ St).card ≤ 2 := (card_union_le _ _).trans (by omega)
  -- every proper support meets the boundary of `A`
  have hmeet : ∀ z ∈ Prp, ∃ x ∈ E ∪ St, x ∈ supp g z := by
    intro z hz
    by_cases hzz : z = zA
    · subst hzz
      exact ⟨e₀, mem_union_left _ he₀, (mem_filter.1 he₀).1⟩
    obtain ⟨v, hvB, hvA⟩ := exists_mem_supp_of_ne φ hzz
    by_cases hBA : supp g z ⊆ A
    · have hBeq : supp g z = A := eq_of_subset_of_card_le hBA (hmin z hz)
      exact ⟨e₀, mem_union_left _ he₀, hBeq ▸ (mem_filter.1 he₀).1⟩
    · obtain ⟨b, hbB, hbA⟩ := not_subset.1 hBA
      obtain ⟨u, w, ⟨huB, -, huw⟩, huA, hwA⟩ := exists_exit (reflTransGen_supp z hvB hbB) hvA hbA
      refine ⟨u, ?_, huB⟩
      rcases (cyc_adj.1 huw).2 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨huA, h ▸ hwA⟩)
      · refine mem_union_right _ (mem_filter.2 ⟨huA, ?_⟩)
        rw [h, add_sub_cancel_right]
        exact hwA
  -- counting
  have hsub : Prp.erase zA ⊆
      (E ∪ St).biUnion fun x => (Prp.filter fun z => x ∈ supp g z).erase zA := by
    intro z hz
    obtain ⟨hne, hz⟩ := mem_erase.1 hz
    obtain ⟨x, hx, hxz⟩ := hmeet z hz
    exact mem_biUnion.2 ⟨x, hx, mem_erase.2 ⟨hne, mem_filter.2 ⟨hz, hxz⟩⟩⟩
  have hterm : ∀ x ∈ E ∪ St,
      ((Prp.filter fun z => x ∈ supp g z).erase zA).card = r - Full.card - 1 := by
    intro x hx
    have hxA : x ∈ A := by
      rcases mem_union.1 hx with h | h
      · exact (mem_filter.1 h).1
      · exact (mem_filter.1 h).1
    rw [card_erase_of_mem (mem_filter.2 ⟨hzA, hxA⟩)]
    have := hper x
    omega
  have hbig := (card_le_card hsub).trans card_biUnion_le
  rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_erase_of_mem hzA] at hbig
  have hr1 : 1 ≤ r - Full.card := by
    have := hper e₀
    have : 1 ≤ (Prp.filter fun z => e₀ ∈ supp g z).card :=
      card_pos.2 ⟨zA, mem_filter.2 ⟨hzA, (mem_filter.1 he₀).1⟩⟩
    omega
  have : (E ∪ St).card * (r - Full.card - 1) ≤ 2 * (r - Full.card - 1) :=
    Nat.mul_le_mul_right _ hbd
  omega

/-- Every realization of `K_{2r-1}` by the cycle has exactly `(r - 1) n` identifications. -/
theorem sum_card_eq (hr : 2 ≤ r) (hqr : q + 1 = 2 * r - 1) :
    ∑ e, (g e).card = (r - 1) * (q + 1) := by
  have := Fintype.ofFinite (GexV (cyc q) g)
  have hcard : Fintype.card (GexV (cyc q) g) = q + 1 := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
  have hz : ∀ z : GexV (cyc q) g, (supp g z).card = (pairsOf g z).card + 1 := by
    intro z
    have h1 := card_pairsOf_le hL z
    have h2 := card_supp_le (g := g) z
    have h3 := card_filter_add_card_filter_not (s := supp g z) (p := fun v => v + 1 ∈ supp g z)
    have h4 : 1 ≤ ((supp g z).filter fun v => v + 1 ∉ supp g z).card := by
      refine card_pos.2 ?_
      by_contra h
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
      exact supp_ne_univ hL φ hr hqr z (eq_univ_of_add_one_mem (supp_nonempty z) fun v hv => by
        by_contra h'
        exact h hv h')
    omega
  have hsum := sum_card_supp (g := g) hL
  simp_rw [hz, sum_add_distrib, sum_const, card_univ, hcard, smul_eq_mul, mul_one] at hsum
  rw [total_pairs, ← sum_card_pairsOf]
  rw [Nat.sub_mul, one_mul]
  omega

end WLTransfer

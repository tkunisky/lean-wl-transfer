/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.RS.Witness
public import WLTransfer.RS.LowerBound

/-!
# The coefficient of `K_n` for the `(r,S)` witness graph

Let `g` be an assignment for the witness graph `G*` whose expansion is loopless and isomorphic to
`K_n`, `n = mr`, `m ≥ 2`. Then (Lemma 5.14 of arXiv:2611.05366v1):

* Every class of slots contains a slot of a partition clique. Otherwise the class is a single slot
  of a cross clique `Q`, since every edge of `G*` has a partition-clique end; its neighbours are
  then the `r - 1` other slots of `Q`, too few for a vertex of `K_n`. (This replaces the covering
  argument of the paper.)
* Hence the `mr` partition slots meet the `mr` classes bijectively.
* So a slot of a cross clique `Q` is identified with slots of at most one partition clique, by at
  most one identification. The `r` edges at `Q` then carry at most `r` identifications in total. If
  each carries at least one, each carries exactly one.

With `{1} ⊆ S ⊆ {1, …, r-1}` an empty identification set has coefficient `α_0 = 0` and a single one
has coefficient `α_1 = 1`. So every term of `coeffTop` is `0` or `1`, and the canonical assignment
contributes `1`.
-/

public section

namespace WLTransfer

open SimpleGraph HomIndist Relation

variable {r m : ℕ} {g : OEdge (rsWitness r m) → Finset (Fin r × Fin r)}

/-- The class of a slot. -/
abbrev cls (g : OEdge (rsWitness r m) → Finset (Fin r × Fin r)) (x : RSWV r m × Fin r) :
    GexV (rsWitness r m) g :=
  Quot.mk _ x

theorem edge_has_part (e : OEdge (rsWitness r m)) :
    (∃ a, e.1.1 = .part a) ∨ (∃ a, e.1.2 = .part a) := by
  rcases rsWitness_adj_cases e.2.2 with ⟨a, c, h1, -, -⟩ | ⟨a, c, h1, -, -⟩
  · exact Or.inl ⟨a, h1⟩
  · exact Or.inr ⟨a, h1⟩

theorem eqvGen_part {x y : RSWV r m × Fin r} (h : EqvGen (gexRel (rsWitness r m) g) x y) :
    x = y ∨ ∃ a k, cls g (.part a, k) = cls g x := by
  induction h with
  | rel x y hxy =>
    right
    obtain ⟨e, he, h1, h2⟩ := hxy
    rcases edge_has_part e with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a, x.2, by rw [show ((RSWV.part a, x.2) : RSWV r m × Fin r) = x from
        Prod.ext (h1.trans ha).symm rfl]⟩
    · refine ⟨a, y.2, ?_⟩
      rw [show ((RSWV.part a, y.2) : RSWV r m × Fin r) = y from Prod.ext (h2.trans ha).symm rfl]
      exact (Quot.sound ⟨e, he, h1, h2⟩).symm
  | refl => exact Or.inl rfl
  | symm x y hxy ih =>
    rcases ih with h | ⟨a, k, hk⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨a, k, hk.trans (Quot.eqvGen_sound hxy)⟩
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h
    · exact ih₂
    · exact Or.inr h

variable (hm : 2 ≤ m) (hr : 1 ≤ r)
  (φ : gexGraph (rsWitness r m) g ≃g (⊤ : SimpleGraph (Fin (m * r))))
include hm hr φ

/-- Every class contains a slot of a partition clique. -/
theorem exists_part_cls (z : GexV (rsWitness r m) g) : ∃ a k, cls g (.part a, k) = z := by
  classical
  by_contra hz
  simp only [not_exists] at hz
  obtain ⟨x, rfl⟩ := Quot.exists_rep z
  -- the class of `x` is `{x}`
  have hsing : ∀ y, cls g y = Quot.mk _ x → y = x := fun y hy =>
    ((eqvGen_part (Quot.eqvGen_exact hy)).resolve_right fun ⟨a, k, hk⟩ =>
      hz a k (hk.trans hy))
  obtain ⟨u, i⟩ := x
  cases u with
  | part a => exact hz a i rfl
  | cross c =>
    -- every class is a slot class of `c`
    have hall : ∀ b : GexV (rsWitness r m) g,
        b ∈ Finset.univ.image fun j => cls g (.cross c, j) := by
      intro b
      by_cases hb : b = Quot.mk _ (RSWV.cross c, i)
      · exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hb.symm⟩
      have hadj : (gexGraph (rsWitness r m) g).Adj (Quot.mk _ (RSWV.cross c, i)) b :=
        φ.map_adj_iff.1 ((top_adj _ _).2 (φ.injective.ne (Ne.symm hb)))
      simp only [gexGraph, fromRel_adj] at hadj
      rcases hadj.2 with ⟨u, i', j, -, hu, rfl⟩ | ⟨u, i', j, -, rfl, hu⟩
      · cases hsing _ hu
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
      · cases hsing _ hu
        exact Finset.mem_image.2 ⟨i', Finset.mem_univ _, rfl⟩
    have hcard : Nat.card (GexV (rsWitness r m) g) ≤ r := by
      have := Fintype.ofFinite (GexV (rsWitness r m) g)
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      calc Finset.univ.card ≤ (Finset.univ.image fun j => cls g (.cross c, j)).card :=
            Finset.card_le_card fun b _ => hall b
        _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := by simp
    rw [Nat.card_congr φ.toEquiv, Nat.card_fin] at hcard
    have : 2 * r ≤ m * r := Nat.mul_le_mul_right r hm
    omega

/-- Partition slots meet the classes bijectively; in particular injectively. -/
theorem cls_part_injective :
    Function.Injective fun x : Fin m × Fin r => cls g (.part x.1, x.2) := by
  refine Function.Surjective.injective_of_finite (finProdFinEquiv.trans φ.toEquiv.symm) ?_
  intro z
  obtain ⟨a, k, h⟩ := exists_part_cls hm hr φ z
  exact ⟨(a, k), h⟩


omit hm hr φ in
/-- Two oriented edges with the same cross end and the same partition end are equal. -/
theorem oEdge_eq_of_ends {c : Cross r m} {a : Fin m} {e e' : OEdge (rsWitness r m)}
    (he : (e.1.1 = .cross c ∧ e.1.2 = .part a) ∨ (e.1.1 = .part a ∧ e.1.2 = .cross c))
    (he' : (e'.1.1 = .cross c ∧ e'.1.2 = .part a) ∨ (e'.1.1 = .part a ∧ e'.1.2 = .cross c)) :
    e = e' := by
  have h1 := e.2.1
  have h2 := e'.2.1
  apply Subtype.ext
  rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases he' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
  · exact Prod.ext (ha.trans ha'.symm) (hb.trans hb'.symm)
  · rw [ha, hb] at h1; rw [ha', hb'] at h2; exact absurd h1 (lt_asymm h2)
  · rw [ha, hb] at h1; rw [ha', hb'] at h2; exact absurd h1 (lt_asymm h2)
  · exact Prod.ext (ha.trans ha'.symm) (hb.trans hb'.symm)

/-- The slot index on the cross end `c` of an edge. -/
noncomputable def crossIdx (c : Cross r m) (e : OEdge (rsWitness r m)) (p : Fin r × Fin r) :
    Fin r := by
  classical
  exact if e.1.1 = .cross c then p.1 else p.2

/-- The slot index on the partition end of an edge with cross end `c`. -/
noncomputable def partIdx (c : Cross r m) (e : OEdge (rsWitness r m)) (p : Fin r × Fin r) :
    Fin r := by
  classical
  exact if e.1.1 = .cross c then p.2 else p.1

omit hm hr φ in
theorem incident_rel {c : Cross r m} {e : OEdge (rsWitness r m)}
    (he : e.1.1 = .cross c ∨ e.1.2 = .cross c) {p : Fin r × Fin r} (hp : p ∈ g e) :
    ∃ a, ((e.1.1 = .cross c ∧ e.1.2 = .part a) ∨ (e.1.1 = .part a ∧ e.1.2 = .cross c)) ∧
      cls g (.cross c, crossIdx c e p) = cls g (.part a, partIdx c e p) := by
  classical
  have hrel : cls g (e.1.1, p.1) = cls g (e.1.2, p.2) := Quot.sound ⟨e, hp, rfl, rfl⟩
  by_cases h1 : e.1.1 = .cross c
  · obtain ⟨a, ha⟩ : ∃ a, e.1.2 = .part a := by
      rcases edge_has_part e with ⟨a, ha⟩ | h
      · rw [h1] at ha; cases ha
      · exact h
    refine ⟨a, Or.inl ⟨h1, ha⟩, ?_⟩
    simp only [crossIdx, partIdx, h1, ↓reduceIte]
    rw [← h1, ← ha]
    exact hrel
  · have h2 : e.1.2 = .cross c := he.resolve_left h1
    obtain ⟨a, ha⟩ : ∃ a, e.1.1 = .part a := by
      rcases edge_has_part e with h | ⟨a, ha⟩
      · exact h
      · rw [h2] at ha; cases ha
    refine ⟨a, Or.inr ⟨ha, h2⟩, ?_⟩
    simp only [crossIdx, partIdx, h1, ↓reduceIte]
    rw [← h2, ← ha]
    exact hrel.symm

open scoped Classical in
/-- The identifications on the edges at a cross clique `c` total at most `r`. -/
theorem sum_card_le (c : Cross r m) :
    ∑ e ∈ Finset.univ.filter (fun e : OEdge (rsWitness r m) =>
      e.1.1 = .cross c ∨ e.1.2 = .cross c), (g e).card ≤ r := by
  classical
  rw [← Finset.card_sigma]
  calc _ ≤ (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_le_card_of_injOn (fun x => crossIdx c x.1 x.2)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        rintro ⟨e, p⟩ hx ⟨e', p'⟩ hy hxy
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx hy hxy
        obtain ⟨a, hae, ha⟩ := incident_rel hx.1 hx.2
        obtain ⟨a', hae', ha'⟩ := incident_rel hy.1 hy.2
        rw [hxy, ha'] at ha
        have hinj := @cls_part_injective r m g hm hr φ (a', partIdx c e' p') (a, partIdx c e p) ha
        simp only [Prod.mk.injEq] at hinj
        obtain ⟨rfl, hk⟩ := hinj
        obtain rfl := oEdge_eq_of_ends hae hae'
        have hp : p = p' := by
          unfold crossIdx at hxy
          unfold partIdx at hk
          split_ifs at hxy hk
          · exact Prod.ext hxy hk.symm
          · exact Prod.ext hk.symm hxy
        rw [hp]
    _ = r := by simp

omit hm hr φ in
/-- The oriented edge joining two adjacent vertices. -/
noncomputable def mkOEdge {u v : RSWV r m} (h : (rsWitness r m).Adj u v) : OEdge (rsWitness r m) :=
  if h' : u < v then ⟨(u, v), h', h⟩ else
    ⟨(v, u), lt_of_le_of_ne (not_lt.1 h') ((rsWitness r m).ne_of_adj h).symm, h.symm⟩

omit hm hr φ in
theorem mkOEdge_ends {u v : RSWV r m} (h : (rsWitness r m).Adj u v) :
    ((mkOEdge h).1.1 = u ∧ (mkOEdge h).1.2 = v) ∨ ((mkOEdge h).1.1 = v ∧ (mkOEdge h).1.2 = u) := by
  unfold mkOEdge
  split_ifs <;> simp

omit hm hr φ in
open scoped Classical in
/-- A cross clique has at least `r` edges. -/
theorem le_card_incident (c : Cross r m) :
    r ≤ (Finset.univ.filter (fun e : OEdge (rsWitness r m) =>
      e.1.1 = .cross c ∨ e.1.2 = .cross c)).card := by
  classical
  let f : Fin r → OEdge (rsWitness r m) := fun l =>
    mkOEdge (rsWitness_adj_part_cross.2 ⟨l, rfl⟩ : (rsWitness r m).Adj (.part (c.1.1 l)) (.cross c))
  have hf : Function.Injective f := by
    intro l l' h
    have e1 : ((f l).1.1 = .part (c.1.1 l) ∧ (f l).1.2 = .cross c) ∨
        ((f l).1.1 = .cross c ∧ (f l).1.2 = .part (c.1.1 l)) := mkOEdge_ends _
    have e2 : ((f l').1.1 = .part (c.1.1 l') ∧ (f l').1.2 = .cross c) ∨
        ((f l').1.1 = .cross c ∧ (f l').1.2 = .part (c.1.1 l')) := mkOEdge_ends _
    rw [h] at e1
    apply c.2.injective
    rcases e1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases e2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩
    · exact RSWV.part.inj (h1.symm.trans h2)
    · exact absurd (h1.symm.trans h2) (by simp)
    · exact absurd (h1.symm.trans h2) (by simp)
    · exact RSWV.part.inj (h1'.symm.trans h2')
  calc r = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    _ ≤ (Finset.univ.filter (fun e : OEdge (rsWitness r m) =>
          e.1.1 = .cross c ∨ e.1.2 = .cross c)).card := by
        apply Finset.card_le_card
        intro e he
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases mkOEdge_ends (rsWitness_adj_part_cross.2 ⟨l, rfl⟩ :
          (rsWitness r m).Adj (.part (c.1.1 l)) (.cross c)) with ⟨-, h⟩ | ⟨h, -⟩
        · exact Or.inr h
        · exact Or.inl h

open scoped Classical in
/-- If every edge carries an identification, every edge carries exactly one. -/
theorem card_le_one_of_nonempty (hne : ∀ e, (g e).Nonempty) (e₀ : OEdge (rsWitness r m)) :
    (g e₀).card ≤ 1 := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Cross r m, e₀.1.1 = .cross c ∨ e₀.1.2 = .cross c := by
    rcases rsWitness_adj_cases e₀.2.2 with ⟨a, c, -, h, -⟩ | ⟨a, c, -, h, -⟩
    · exact ⟨c, Or.inr h⟩
    · exact ⟨c, Or.inl h⟩
  set E := Finset.univ.filter (fun e : OEdge (rsWitness r m) =>
    e.1.1 = .cross c ∨ e.1.2 = .cross c) with hE
  have h₀ : e₀ ∈ E := by simp [hE, hc]
  have hsum := sum_card_le hm hr φ c
  have hcard := le_card_incident c
  rw [← hE] at hsum hcard
  rw [← Finset.add_sum_erase _ _ h₀] at hsum
  have hrest : (E.erase e₀).card • 1 ≤ ∑ e ∈ E.erase e₀, (g e).card :=
    Finset.card_nsmul_le_sum _ _ _ fun e _ => (hne e).card_pos
  rw [Finset.card_erase_of_mem h₀, smul_eq_mul, mul_one] at hrest
  omega


section Coefficient

open scoped Classical

variable {S : Finset ℕ} (hS₁ : 1 ∈ S) (hS₀ : 0 ∉ S)
include hS₁ hS₀

omit hm hr φ hS₁ in
theorem moebius_indS_empty : moebius (indS S) (∅ : Finset (Fin r × Fin r)) = 0 := by
  simp [indS, hS₀]

omit hm hr φ in
theorem moebius_indS_singleton (q : Fin r × Fin r) : moebius (indS S) {q} = 1 := by
  rw [moebius_singleton]
  simp [indS, hS₁, hS₀]

theorem prod_moebius_of_nonempty (hne : ∀ e, (g e).Nonempty) :
    ∏ e, moebius (indS S) (g e) = 1 :=
  Finset.prod_eq_one fun e _ => by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1
      (le_antisymm (card_le_one_of_nonempty hm hr φ hne e) (hne e).card_pos)
    rw [hq, moebius_indS_singleton hS₁ hS₀]

theorem prod_moebius_nonneg : 0 ≤ ∏ e, moebius (indS S) (g e) := by
  by_cases hne : ∀ e, (g e).Nonempty
  · rw [prod_moebius_of_nonempty hm hr φ hS₁ hS₀ hne]
    exact zero_le_one
  · push Not at hne
    obtain ⟨e, he⟩ := hne
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by rw [he, moebius_indS_empty hS₀])]

end Coefficient

omit hm hr φ in
theorem canonAssign_rsWitness_nonempty (e : OEdge (rsWitness r m)) :
    (canonAssign (rsWitness r m) (rsTup r m) e).Nonempty := by
  rcases rsWitness_adj_cases e.2.2 with ⟨a, c, h1, h2, l, hl⟩ | ⟨a, c, h1, h2, l, hl⟩
  · exact ⟨(c.1.2 l, l), by simp [canonAssign, coinc, h1, h2, rsTup, hl]⟩
  · exact ⟨(l, c.1.2 l), by simp [canonAssign, coinc, h1, h2, rsTup, hl]⟩

omit hm hr φ in
open scoped Classical in
/-- `β(G*, K_n) ≥ 1` (Lemma 5.14). -/
theorem one_le_coeffTop_rsWitness (hr : 2 ≤ r) (hm : r + 1 ≤ m) {S : Finset ℕ} (hS₁ : 1 ∈ S)
    (hS₀ : 0 ∉ S) : 1 ≤ coeffTop (rsWitness r m) r S (m * r) := by
  classical
  have hiso : Nonempty (gexGraph (rsWitness r m) (canonAssign (rsWitness r m) (rsTup r m)) ≃g
      (⊤ : SimpleGraph (Fin (m * r)))) :=
    ⟨(canonIsoTopRS hr (by omega)).trans (Iso.completeGraph finProdFinEquiv)⟩
  unfold coeffTop
  have hone : ∏ e, moebius (indS S) (canonAssign (rsWitness r m) (rsTup r m) e) = 1 :=
    prod_moebius_of_nonempty (by omega) (by omega) hiso.some hS₁ hS₀
      canonAssign_rsWitness_nonempty
  rw [← hone]
  convert Finset.single_le_sum (f := fun g : OEdge (rsWitness r m) → Finset (Fin r × Fin r) =>
    ∏ e, moebius (indS S) (g e)) (fun g hg => ?_) ?_
  · obtain ⟨φ⟩ := (Finset.mem_filter.1 hg).2.2
    exact prod_moebius_nonneg (by omega) (by omega) φ hS₁ hS₀
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, gexLoopless_rsWitness, hiso⟩

end WLTransfer

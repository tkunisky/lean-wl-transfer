/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import WLTransfer.Expansion.Quotient

/-!
# Labelled witnesses and their canonical expansions

Label the `r` slots of every vertex `u` of `G` injectively by `tup u : Fin r → L`. The canonical
assignment identifies, along every edge, the slots with equal labels:
`canonAssign G tup (u, v) = coinc (tup u) (tup v)`. Its gadget expansion is the complete graph on
`L` when

* (i) for every label `x`, the vertices whose slots carry `x` are connected in `G` through such
  vertices (the Krausz class of `x` induces a connected subgraph);
* (ii) every two distinct labels are carried by one vertex;
* every label is carried by some vertex.

This is the realization criterion, Lemma 4.10 and Lemma 5.9 of arXiv:2611.05366v1, in the direction
that the lower bounds use.
-/

@[expose] public section

namespace WLTransfer

open SimpleGraph HomIndist Relation

variable {V : Type} [Fintype V] [LinearOrder V] {r : ℕ} {L : Type*} [DecidableEq L]
  (G : SimpleGraph V) (tup : V → Fin r → L)

/-- The canonical assignment: identify slots with equal labels along every edge. -/
def canonAssign (e : OEdge G) : Finset (Fin r × Fin r) := coinc (tup e.1.1) (tup e.1.2)

/-- `u` and `w` are adjacent and both carry the label `x`. -/
def LabelAdj (x : L) (u w : V) : Prop :=
  G.Adj u w ∧ (∃ i, tup u i = x) ∧ ∃ j, tup w j = x

variable {G tup}

/-- The label carried by a class of slots of the canonical expansion. -/
def labelOf : GexV G (canonAssign G tup) → L :=
  Quot.lift (fun x => tup x.1 x.2) (by
    rintro x y ⟨e, he, h1, h2⟩
    simp only [canonAssign, coinc, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [h1, h2]
    exact he)

omit [Fintype V] in
@[simp] theorem labelOf_mk (x : V × Fin r) :
    labelOf (Quot.mk (gexRel G (canonAssign G tup)) x) = tup x.1 x.2 := rfl

omit [Fintype V] in
/-- Slots with equal labels at adjacent vertices are identified. -/
theorem mk_eq_mk_of_adj {u w : V} (h : G.Adj u w) {i j : Fin r} (hij : tup u i = tup w j) :
    Quot.mk (gexRel G (canonAssign G tup)) (u, i) = Quot.mk _ (w, j) := by
  rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hlt
  · apply Quot.sound
    refine ⟨⟨(u, w), hlt, h⟩, ?_, rfl, rfl⟩
    simp [canonAssign, coinc, hij]
  · apply (Quot.sound _).symm
    refine ⟨⟨(w, u), hlt, h.symm⟩, ?_, rfl, rfl⟩
    simp [canonAssign, coinc, hij]

omit [Fintype V] in
/-- Slots with equal labels at vertices joined through the Krausz class are identified. -/
theorem mk_eq_mk_of_reflTransGen (htup : ∀ u, Function.Injective (tup u)) {x : L} {u w : V}
    (h : ReflTransGen (LabelAdj G tup x) u w) {i j : Fin r} (hi : tup u i = x)
    (hj : tup w j = x) :
    Quot.mk (gexRel G (canonAssign G tup)) (u, i) = Quot.mk _ (w, j) := by
  induction h generalizing j with
  | refl => rw [htup u (hi.trans hj.symm)]
  | tail _ hstep ih =>
    obtain ⟨hadj, ⟨k, hk⟩, -⟩ := hstep
    exact (ih hk).trans (mk_eq_mk_of_adj hadj (hk.trans hj.symm))

variable (htup : ∀ u, Function.Injective (tup u))
  (hconn : ∀ x u w, (∃ i, tup u i = x) → (∃ j, tup w j = x) → ReflTransGen (LabelAdj G tup x) u w)
include htup hconn

omit [Fintype V] in
theorem labelOf_injective : Function.Injective (labelOf (G := G) (tup := tup)) := by
  intro a b h
  induction a using Quot.ind with
  | mk x =>
  induction b using Quot.ind with
  | mk y =>
  simp only [labelOf_mk] at h
  exact mk_eq_mk_of_reflTransGen htup (hconn _ _ _ ⟨x.2, rfl⟩ ⟨y.2, h.symm⟩) rfl h.symm

omit hconn [Fintype V] in
/-- The canonical expansion has no loops. -/
theorem gexLoopless_canonAssign : GexLoopless G (canonAssign G tup) := by
  intro u i j hij h
  have := congrArg labelOf h
  simp only [labelOf_mk] at this
  exact hij (htup u this)

/-- The realization criterion: the canonical expansion is the complete graph on the labels. -/
noncomputable def canonIsoTop (hsurj : ∀ x, ∃ u i, tup u i = x)
    (hcov : ∀ x y, x ≠ y → ∃ u i j, tup u i = x ∧ tup u j = y) :
    gexGraph G (canonAssign G tup) ≃g (⊤ : SimpleGraph L) where
  toEquiv := Equiv.ofBijective labelOf ⟨labelOf_injective htup hconn, fun x => by
    obtain ⟨u, i, hi⟩ := hsurj x
    exact ⟨Quot.mk _ (u, i), hi⟩⟩
  map_rel_iff' {a b} := by
    show (⊤ : SimpleGraph L).Adj (labelOf a) (labelOf b) ↔ _
    rw [top_adj]
    constructor
    · intro hne
      obtain ⟨u, i, j, hi, hj⟩ := hcov _ _ hne
      have hij : i ≠ j := fun h => hne (by rw [← hi, ← hj, h])
      have ha : Quot.mk (gexRel G (canonAssign G tup)) (u, i) = a :=
        labelOf_injective htup hconn (by rw [labelOf_mk, hi])
      have hb : Quot.mk (gexRel G (canonAssign G tup)) (u, j) = b :=
        labelOf_injective htup hconn (by rw [labelOf_mk, hj])
      exact ⟨fun hab => hne (congrArg labelOf hab), Or.inl ⟨u, i, j, hij, ha, hb⟩⟩
    · rintro ⟨-, ⟨u, i, j, hij, rfl, rfl⟩ | ⟨u, i, j, hij, rfl, rfl⟩⟩
      · simpa using (htup u).ne hij
      · simpa using ((htup u).ne hij).symm

end WLTransfer

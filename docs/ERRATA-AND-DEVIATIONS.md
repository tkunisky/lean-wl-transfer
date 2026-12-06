# Errata and deviations

This record lists where the Lean statements and proofs differ from the printed sources, and why.
An *erratum* is a printed assertion that is false as written. A *deviation* is a deliberate
difference that is not a source error: a convention, a reformulated statement, an argument the
source leaves out and the formalization supplies, or a different proof route. A step that the source
asserts without proof, but which is true, is listed as a deviation (a proof supplement), not as an
erratum.

Sources, with the pinned versions used:

- **[KS]** D. Kunisky and H. Sawczuk, *Transfer of Weisfeiler–Leman equivalence under graph
  operations*, [arXiv:2611.05366v1](https://arxiv.org/abs/2611.05366v1).
- **[N]** D. Neuen, *Homomorphism-distinguishing closedness for graphs of bounded tree-width*,
  [arXiv:2304.07011v2](https://arxiv.org/abs/2304.07011v2) (STACS 2024).

Locations are theorem numbers in the compiled PDF of the pinned version. Entries are counted, not
occurrences. No erratum was found in either source. The six theorems listed in the README are proved
with only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations |
|---|---|---|
| [KS] | 0 | 28 |
| [N] | 0 | 2 |
| Total | 0 | 30 |

## [KS] Kunisky–Sawczuk, arXiv:2611.05366v1

### Errata

None.

### Deviations

#### Statements

1. **Theorems 1.3 and 1.5, the transfer parameter.** `τ(k)` is "the minimum value of `t`" with the
   implication for all graphs. Lean states it as `IsLeast` (or membership in, or a lower bound of)
   the set of `t ≥ 1` with the implication for all graphs on `Fin n₁` and `Fin n₂`. The restriction
   `t ≥ 1` is the range of Definition 1.2. Every finite graph is isomorphic to one on some `Fin n`,
   and `WLEquiv` is invariant under isomorphism.
2. **Theorem 1.3** is stated as two declarations, `WLTransfer.isLeast_wlTransfer_lineGraph_one`
   (`k = 1`) and `WLTransfer.isLeast_wlTransfer_lineGraph_of_two_le` (`k ≥ 2`).
3. **Theorem 1.5** is stated as three declarations, one per item. The upper bound
   `τ_{r,S}(k) ≤ rk + r - 1` of item 1 is stated as `rk + r - 1` belonging to the set whose least
   element is `τ_{r,S}(k)`. This is equivalent, because that set is closed upwards, as WL
   equivalence gets finer as `k` grows (`HomIndist.WLEquiv.mono`).
4. **Definition 1.2.** `HomIndist.WLEquiv k` is defined for every natural number `k`
   by the formula of Definition 1.2, which the paper states for `k ≥ 1`. No main result uses
   `k = 0`.
5. **Definition 1.4.** `WLTransfer.rsLineGraph r S H` is defined for every `r` and `S`, with `P ≠ Q`
   as part of the adjacency so that the graph is loopless. This agrees with the paper whenever
   `S ⊆ {0, …, r - 1}`, which every main result assumes.
6. **Theorem 2.7.** Only its first sentence, Neuen's theorem, is stated as a theorem
   (`HomIndist.exists_wlEquiv_homCount_ne_of_not_treewidthLE`), in the treewidth of Definition 2.4.
   The second sentence (Lemma 6 of Seppelt, arXiv:2302.11290) is not formalized. See deviation 26.

#### Proof supplements

Steps that the paper uses without proof. Each is true. The Lean development either proves it or
takes a route that does not need it, as each item says.

7. **§4.3 and §5, `tw(K_n) = n - 1`.** Used in Lemmas 4.12 and 4.15 and in Corollaries 5.15, 5.18
   and 5.24, in both directions. The lower bound follows from a degeneracy lemma: a nonempty graph
   of treewidth at most `k` has a vertex of degree at most `k` (`HomIndist.treewidthLE_top_iff`).
8. **Definition 2.4, the note "`tw(G) ≤ 1` exactly when `G` is a forest".** Both directions are
   used in §4.4. See [`HomIndist/Treewidth/Forest.lean`](../HomIndist/Treewidth/Forest.lean).
9. **Definition 1.2, the remark that WL equivalence gets finer as `k` grows.** Proved as
   `HomIndist.WLEquiv.mono`. It is also what turns failure at `t = 2k` into the lower bound
   `τ_L(k) ≥ 2k + 1` in Lemma 4.15.
10. **Theorem 2.7, the deduction "Consequently".** Seppelt's lemma gives `Γ ⊆ cl(𝒯_k)`, and
    closedness gives `cl(𝒯_k) = 𝒯_k`. The Lean proof does not need this step (deviation 26).
11. **§4.1, transpose-closedness of the line graph gadget family.** Not needed in Lean: the
    ordered line graph is built on darts, and no orientation of `G` is chosen.
12. **Lemma 4.7 and Corollary 4.18, removing isolated vertices.** The footnote to Lemma 4.7 and the
    proof of Corollary 4.18 use `hom(G' ⊔ K̄_i, X) = |V(X)|^i hom(G', X)` and
    `|V(L(H))| = hom(K₂, H)/2`, and need the treewidth of `G'` to be at most that of `G`. Not needed
    in Lean: the gadget expansion holds for every `G`, isolated vertices included (deviation 27).
13. **Lemma 4.12, `G*` has no isolated vertices.** Needed to apply Lemma 4.10 and Lemma 3.8 to `G*`.
    It holds for `n ≥ 3`.
14. **Lemma 4.16, a closed walk in a tree has an immediate backtrack.** Take the vertex of the walk
    farthest from its start.
15. **Proposition 4.17, "forests follow componentwise".** Gadget expansion commutes with disjoint
    union.
16. **Definition 2.11, the matrix identities for transposition and parallel composition of
    bi-labeled graphs.**
    Not needed in Lean, which does not use homomorphism matrices.
17. **Lemma 4.4, the representation claim.** Uses Proposition 4.3, and the identification of the
    contraction with a homomorphism count on an arbitrary finite index set. Not needed in the Lean
    route.
18. **Lemma 4.15, finiteness of `Γ`.** Holds because Lemma 3.8 sums over finitely many assignments.
    The Lean route never groups graphs by isomorphism class.
19. **Definition 3.5, the empty target graph.** The paper's index set starts at `n ≥ 1`, but the
    lemmas are applied to every graph, including the graph with no vertices. Every identity holds
    there trivially, and Lean's sums over an empty vertex type need no special case.
20. **Lemma 4.7, the bound `tw(gex_g(G)) ≤ 2 tw(G) + 1`.** Lemma 4.6 gives
    `max{2 tw(G) + 1, 2}`. Both are at most `2k + 1` for `k ≥ 1`, which is all the proof needs.
21. **Definitions 4.8 and 4.9, the canonical assignment.** Naming the gadget on each edge requires
    an orientation of `G` and an order on each edge of `H`. Any choice works.
22. **§3 and §4, homomorphisms from graphs with loops.** `hom` is defined for simple graphs
    (Definition 1.2), but §3 and §4 apply it to expansions that may have loops. Lean's `SimpleGraph` has no loops, so an assignment whose expansion has a loop is
    shown to contribute `0` (`WLTransfer.GexLoopless`).
23. **Lemma 5.9, the direction used by Proposition 5.11.** "(i) and (ii) imply
    `gex_{g*}(G*) ≅ K_n`" is proved in Lean for arbitrary labelled witnesses
    (`WLTransfer.canonIsoTop`).
24. **Lemma 5.14 and Proposition 5.23.** Lemma 5.14 needs that every gadget identifies something,
    which holds because `α₀ = 0` when `0 ∉ S`. Proposition 5.23 needs that each class of `R`
    restricts to the whole path `C_n[V_i]`, that `1 ≤ t_e ≤ r` before applying (†), and that every
    identification on an edge `e` lies in a class whose support contains `e`.
25. **Corollary 5.24, `tw(C_n) ≤ 2`.** A path decomposition with bags `{0, i, i + 1}`
    (`WLTransfer.treewidthLE_cyc`).

#### Proof routes

26. **Lower bounds: Dedekind's lemma in place of Theorem 2.7.** Lemma 4.15 and Corollaries 5.15
    and 5.24 apply Theorem 2.7 to the linear combination `Σ_γ β(G, γ) hom(γ, ·)`. The Lean proof
    instead evaluates the expansion at tensor products `H_i ⊗ X` and applies Dedekind's lemma
    (linear independence of distinct multiplicative functions `hom(γ, ·)`). If
    `hom(G, Φ(·))` were `WL(t)`-invariant, then `hom(K_N, ·)` would be too, which Neuen's theorem
    for `K_N` alone rules out. This uses neither Seppelt's lemma nor Lovász's theorem beyond complete
    graphs. See [`WLTransfer/LowerBound/Main.lean`](../WLTransfer/LowerBound/Main.lean) and
    [`WLTransfer/RS/LowerBound.lean`](../WLTransfer/RS/LowerBound.lean).
27. **Gadget expansions on ordered cliques.** The ordered line graph has the darts of `H` as
    vertices, and the ordered `(r,S)`-line graph the injective `r`-tuples that span cliques. Then
    `2^{|V(G)|} hom(G, L(H))` and `r!^{|V(G)|} hom(G, Λ_{r,S}(H))` expand exactly for every `G`, so
    the reductions to graphs without isolated vertices are not needed.
28. **§5, three counting arguments.**
    - *Lemma 5.14, the covering step.* The paper joins two cross cliques through `R`. Lean uses a
      degree count: a class with no partition-clique slot is a single slot of a cross clique `Q`,
      with only the `r - 1` other slots of `Q` as neighbours, too few for a vertex of `K_n` when
      `n > r`.
    - *Lemma 5.22 and Proposition 5.23, arc packing.* Lean never represents supports as cyclic
      intervals. A class's own identifications connect its support with at least `|A| - 1` cycle
      edges, which bounds the number of boundary vertices of each support. The identity
      `Σ_e |g(e)| = (r - 1) n` comes from the same bounds.
    - *Item 3 of Theorem 1.5 does not use `1 ∈ S`.* The Lean proof uses only `0 ∉ S`, `r ∉ S`, (†)
      and `α_{r-1} ≠ 0`. The statement keeps `1 ∈ S`, as in the paper.

## [N] Neuen, arXiv:2304.07011v2

### Errata

None.

### Deviations

1. **Theorem 1.2, the statement.** Lean states it in the language of [KS]: for `k ≥ 1` and a graph
   `F` on `Fin m` with `tw(F) > k` (Definition 2.4 of [KS]), there are graphs `H₁`, `H₂` with
   `H₁ ≡_{WL(k)} H₂` and `hom(F, H₁) ≠ hom(F, H₂)`. This is the form used by [KS]. Definition 2.4 is
   the standard notion of treewidth that [N] uses. The Lean proof does not need `k ≥ 1`.
2. **Theorem 1.2, the proof route.** The Lean proof avoids Roberson's oddomorphisms, pebble games
   and the passage from games to homomorphism counts. It shows that `CFI(F, ∅)` and `CFI(F, {u₀})`
   are `WL(k)`-equivalent and distinguished by `hom(F, ·)` whenever `F` has a haven of order `k + 2`,
   using a static form of the Duplicator strategy of [N]. The remaining input, treewidth greater than
   `k` gives a haven of order `k + 2`, is the hard direction of the Seymour–Thomas duality theorem,
   proved in full as `HomIndist.nonempty_haven_of_not_treewidthLE`. See
   [`HomIndist/Closedness/Treewidth.lean`](../HomIndist/Closedness/Treewidth.lean).

## Outside the scope of the formalization

- The open range `2 ≤ k ≤ r - 1` of Theorem 1.5 beyond the bounds of items 1 and 3.
- Lemma 5.20 of [KS], which gives sufficient conditions for (†). The Lean statement of item 3
  assumes (†) and `α_{r-1} ≠ 0` as hypotheses, as the paper does.
- The alternative arguments that [KS] mentions but does not use: the counting-logic upper bound,
  Proposition 2 of Yang, and the covering argument of Remark 4.19.

## Sources used only as references

- T. Seppelt, *Logical equivalences, homomorphism indistinguishability, and forbidden minors*,
  arXiv:2302.11290v4. Its Lemma 6 is the second sentence of Theorem 2.7 of [KS], which the Lean
  proof does not use.

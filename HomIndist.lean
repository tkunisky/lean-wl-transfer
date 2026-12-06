/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.WLEquiv
public import HomIndist.Basic.HomCount
public import HomIndist.Basic.Treewidth
public import HomIndist.Basic.WLEquiv
public import HomIndist.Basic.Twins
public import HomIndist.Combinatorics.Moebius
public import HomIndist.Combinatorics.Dedekind
public import HomIndist.Basic.TensorProd
public import HomIndist.Basic.CompleteGraph
public import HomIndist.Combinatorics.EdgeParity
public import HomIndist.CFI.Basic
public import HomIndist.CFI.Lifts
public import HomIndist.Treewidth.Haven
public import HomIndist.CFI.StaticLift
public import HomIndist.Treewidth.Partial
public import HomIndist.Treewidth.Separation
public import HomIndist.Treewidth.Shift
public import HomIndist.Treewidth.Glue
public import HomIndist.Treewidth.Star
public import HomIndist.Treewidth.Duality
public import HomIndist.Closedness.Treewidth
public import HomIndist.Treewidth.Degeneracy
public import HomIndist.Treewidth.Forest
public import HomIndist.Frozen.Neuen

/-!
# Homomorphism indistinguishability

General theory of homomorphism counts, treewidth and Weisfeiler–Leman equivalence, kept separate
from the paper-specific `WLTransfer` library so that it can later stand alone. This root imports
the whole library, including Neuen's theorem (`HomIndist.Frozen.Neuen`).
-/

/-
Copyright (c) 2026 Dmitriy Kunisky, Hamilton Sawczuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky, Hamilton Sawczuk
-/
module

public import HomIndist.Frozen.Neuen
public import WLTransfer.Frozen.LineGraphOne
public import WLTransfer.Frozen.LineGraphOfTwoLe
public import WLTransfer.Frozen.RSLineGraphBounds
public import WLTransfer.Frozen.RSLineGraphOfLe
public import WLTransfer.Frozen.RSLineGraphCycle

/-!
# Axiom audit

Run `lake env lean WLTransferChallenges/AxiomsAudit.lean > axioms.log 2>&1` and check the log with
`python3 scripts/check_axioms.py axioms.log WLTransferChallenges/AxiomsAudit.lean`.
-/

#print axioms HomIndist.exists_wlEquiv_homCount_ne_of_not_treewidthLE
#print axioms WLTransfer.isLeast_wlTransfer_lineGraph_one
#print axioms WLTransfer.isLeast_wlTransfer_lineGraph_of_two_le
#print axioms WLTransfer.wlTransfer_rsLineGraph_bounds
#print axioms WLTransfer.isLeast_wlTransfer_rsLineGraph_of_le
#print axioms WLTransfer.two_mul_sub_two_mem_lowerBounds_wlTransfer_rsLineGraph

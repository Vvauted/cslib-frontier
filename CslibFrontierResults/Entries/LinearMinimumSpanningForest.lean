/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Linear
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.LinearTime

register_result "khanna-putterman-song-linear-msf-comparisons" where
  title := "The deterministic comparison complexity of minimum spanning forests is linear"
  topic := "graph algorithms"
  sources := [
    { paper := KhannaPuttermanSong2026,
      theorem := "Theorem 4.1",
      locator := "§4, p. 25 (T* defined in §1.1, p. 5); final.pdf at commit 0072335" }
  ]
  theorems := [
    Cslib.Query.exists_msf_program_countQueries_le
  ]
  scope := "One absolute constant C : ℕ such that for every finite multigraph \
    ends : E → Sym2 V with edge set S : Finset E (parallel edges, self-loops and disconnected \
    graphs allowed) there is a comparison program p : FreeM (LEQuery E) (Finset E), chosen \
    before the weights, that for every injective w : E → W into a linear order (W : Type) \
    returns Cslib.Multigraph.msf ends w S against LEQuery.keyOracle w with at most C * #S \
    comparisons on its path. Branches of p that no distinct-weight assignment reaches can be \
    pruned without changing the output, so a correct comparison tree of depth at most C * #S \
    exists: T*(m, n) = O(m) for the decision-tree model of p. 5, over multigraphs, which contain \
    the paper's simple graphs; free computation between comparisons as in that model. Distinct \
    weights as in §2 (p. 11). W : Type is no restriction: injective weights in any universe \
    induce, by LinearOrder.lift', an order on E with the same comparison answers, path and msf; \
    nor is injectivity on all of E, which can be taken to be the graph's edge set. No \
    tie-breaking corollary is registered. The Word-RAM running time of Theorem 1.1 / \
    Corollary 4.2 (combining this bound with the Pettie–Ramachandran Word-RAM algorithm in \
    Cslib.Algorithms.WordRAM.MinimumSpanningForest.optimalMSF_simpleGraph_isMST_spec) is \
    registered in khanna-putterman-song-linear-mst-wordram."

register_result "khanna-putterman-song-linear-mst-wordram" where
  title := "Deterministic linear-time minimum spanning tree and forest on the word RAM"
  topic := "graph algorithms"
  sources := [
    { paper := KhannaPuttermanSong2026,
      theorem := "Theorem 1.1 and Corollary 4.2",
      locator := "§1, p. 1 and §4, p. 25 (ECCC TR26-339 / final.pdf at commit 0072335)" },
    { paper := PettieRamachandran2002,
      theorem := "Theorem 5.8",
      locator := "JACM 49(1), §5.1, pp. 25–27" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.MinimumSpanningForest.linearMSF_wordRAM_spec,
    Cslib.Algorithms.WordRAM.MinimumSpanningForest.linearMSF_connected_multigraph_wordRAM_spec,
    Cslib.Algorithms.WordRAM.MinimumSpanningForest.linearMSF_simpleGraph_isMST_spec
  ]
  scope := "End-to-end Word-RAM realization combining Pettie–Ramachandran Theorem 5.8 with \
    Khanna–Putterman–Song Theorem 4.1 (exists_optDepthMN_le_linear: optDepthMN m n ≤ C * m) via \
    one fixed, width-blind (¬prog.ReadsWidth), random-free (prog.IsRandFree) standard-basis \
    Word-RAM program (Cslib.WordRAM.Basis.standard) independent of the word width w. On raw \
    multigraphs es : List (WeightedEdge n ℕ) encoded via Kruskal.encode es, linearMSF_wordRAM_spec \
    halts in C * (m + n + 1) instructions (ExecutesList) and emits Kruskal.encodeEdges msfEs \
    satisfying IsMinSpanningForest es msfEs. When toSimpleGraph es is connected, \
    linearMSF_connected_multigraph_wordRAM_spec sharpens this to C * (m + 1) instructions and \
    (toSimpleGraph msfEs).IsTree; linearMSF_simpleGraph_isMST_spec gives C * (m + 1) instructions, \
    IsMinSpanningForest (graphEdges G wt) msfEs, and SimpleGraph.IsMST on connected simple graphs \
    G : SimpleGraph (Fin n). Requires logarithmic sufficient word width Fits w \
    (optimalMSFWordBound n m) plus Fits w on edge weights (any larger width w is allowed), uses \
    natural weights (allowing ties) instead of real weights, and carries an additive + 1 \
    small-input term; Remark 2.7's pointer-machine realization remains separate."

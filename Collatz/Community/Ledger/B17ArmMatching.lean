import Mathlib
import Collatz.Community.Ledger.B17StrataPackage

/-! B17 arm_category/arm_best matching, step 1 (delegate
lean-514db225444d, lean-h PREP do-not-submit until taken and
e33e slot frees).

Definitions matching audit/verify_thinking_d_b17_merging_order.c
as specified in the delegate: C = 393218; candidate ratio at a
backward-tree node (u,v) for bounds (B,N) is
max (C*u/B, C*v/N); backward children
x = ((u << (f+1)) - 1)/3, y = (v << (f+1))/3; a node is visited
only if C*x <= 4*B and C*y <= 4*N; arm_best is the minimum
candidate ratio over visited nodes; c1 <= 3 iff best < 4.

This file proves only the abstract core: if the certificate
node is visited and its candidate ratio is < 4, then
best < 4, hence c1 <= 3 under the stated iff. Guards: the
certificate-node visited proof (path bounds from identPath
endpoints + affinity, j <= 11+S, depth <= 10, f <= 20) and
identification of the visited finset with the C recursion are
NOT in this file; c1 <= 3 for the 58 strata is not established
until those land. -/

namespace B17ArmMatching

def C : Nat := 393218

noncomputable def candidate (B N u v : Nat) : ℝ :=
  max (((C * u : Nat) : ℝ) / (B : ℝ)) (((C * v : Nat) : ℝ) / (N : ℝ))

def xChild (u f : Nat) : Nat := ((u <<< (f + 1)) - 1) / 3

def yChild (v f : Nat) : Nat := (v <<< (f + 1)) / 3

def visitBound (B N x y : Nat) : Prop :=
  C * x ≤ 4 * B ∧ C * y ≤ 4 * N

/-- arm_best: minimum candidate ratio over a nonempty finite
set of visited-node candidate ratios. -/
noncomputable def armBest (s : Finset ℝ) (hs : s.Nonempty) : ℝ := s.min' hs

theorem armBest_lt_four_of_mem {s : Finset ℝ} (hs : s.Nonempty)
    {c : ℝ} (hc : c ∈ s) (h4 : c < 4) :
    armBest s hs < 4 :=
  lt_of_le_of_lt (Finset.min'_le s c hc) h4

theorem c1_le_three_of_candidate {s : Finset ℝ} (hs : s.Nonempty)
    {B N u v : Nat}
    (hmem : candidate B N u v ∈ s)
    (h4 : candidate B N u v < 4) :
    armBest s hs < 4 :=
  armBest_lt_four_of_mem hs hmem h4

end B17ArmMatching

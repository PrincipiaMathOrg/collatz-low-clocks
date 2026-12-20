import Mathlib
import Collatz.Community.Ledger.B17ArmMatching

/-! B17 arm matching step 3 (delegate lean-514db225444d, lean-h).
Exact visited-node recursion of audit/verify_thinking_d_b17_merging_order.c
`backward` / `arm_category`, as an inductive predicate:

- `backward(a, m)` considers the root `(a, m)` unconditionally
  (no visit bound on the root);
- a node at depth `d` expands only if `d < 10` (MAXODD = 10) and
  `u % 3 != 0`;
- the C safe-prune guards `C*(2u-1) <= 12*B` and
  `C*(2v-2) <= 12*N` must hold (included exactly: at the boundary
  the floor in the child formula means these are not implied by
  the child visit bounds alone);
- children use `f <= 20` with parity forced by `u % 3`
  (`f` even if `u % 3 = 2`, `f` odd if `u % 3 = 1`, step 2 in C),
  `x = ((u << (f+1)) - 1) / 3`, `y = (v << (f+1)) / 3`, and are
  visited only if `x > 0`, `C*x <= 4*B`, `C*y <= 4*N`;
- `arm_category(A, M, v)` runs `backward` at the forward iterates
  `j = 0 .. v`, where `(a, m)` steps by `a' = T(a)`,
  `m' = T(a + m) - T(a)` with `T` the accelerated Collatz step.

Guards: this file defines the recursion and proves membership /
bound lemmas only. It does NOT yet show the 58-strata certificate
node is visited, and c1 <= 3 is NOT established until that path
argument (identPath endpoints + affinity + prune/bound checks
along the word) lands. -/

namespace B17ArmMatching

/-- Accelerated Collatz step `T` of the C file. -/
def tStepC (x : Nat) : Nat := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Forward pair `(a_j, m_j)` of `arm_category`: `a` steps by `T`,
`m` steps by `T(a + m) - T(a)`. -/
def fwdPair (A M : Nat) : Nat → Nat × Nat
  | 0 => (A, M)
  | j + 1 =>
      let p := fwdPair A M j
      (tStepC p.1, tStepC (p.1 + p.2) - tStepC p.1)

/-- Nodes considered by `backward(a, m)` for bounds `(B, N)`,
with depth. Exact C semantics; see header. -/
inductive Visited (B N a m : Nat) : Nat → Nat → Nat → Prop
  | root : Visited B N a m 0 a m
  | child {d u v f : Nat} (h : Visited B N a m d u v)
      (hd : d < 10) (hmod : u % 3 ≠ 0)
      (hpruneB : C * (2 * u - 1) ≤ 12 * B)
      (hpruneN : C * (2 * v - 2) ≤ 12 * N)
      (hf : f ≤ 20)
      (hfpar : f % 2 = if u % 3 = 2 then 0 else 1)
      (hx : 0 < xChild u f)
      (hbound : visitBound B N (xChild u f) (yChild v f)) :
      Visited B N a m (d + 1) (xChild u f) (yChild v f)

/-- Nodes considered by `arm_category(A, M, v)`: visited in
`backward` at some forward iterate `j ≤ v`. -/
def Considered (B N A M v u w : Nat) : Prop :=
  ∃ j ≤ v, ∃ d, Visited B N (fwdPair A M j).1 (fwdPair A M j).2 d u w

theorem visited_depth_le_ten {B N a m d u v : Nat}
    (h : Visited B N a m d u v) : d ≤ 10 := by
  induction h with
  | root => exact Nat.zero_le 10
  | child _ hd _ _ _ _ _ _ _ ih => omega

theorem visited_child_bound {B N a m d u v : Nat}
    (h : Visited B N a m d u v) (hd : 0 < d) :
    visitBound B N u v := by
  cases h with
  | root => omega
  | child _ _ _ _ _ _ _ _ hbound => exact hbound

theorem considered_root (B N A M v j : Nat) (hj : j ≤ v) :
    Considered B N A M v (fwdPair A M j).1 (fwdPair A M j).2 :=
  ⟨j, hj, 0, Visited.root⟩

/-- A considered node with candidate ratio `< 4` forces
`armBest < 4` for every nonempty finset of candidate ratios
containing it. This is the `best < 4` half of the C category
test (`bp < 4*bq`, category at most 3); identifying the finset
with the C `consider` accumulation and exhibiting the visited
certificate node remain for the next step. -/
theorem armBest_lt_four_of_considered {B N A M v u w : Nat}
    (_hc : Considered B N A M v u w)
    (h4 : candidate B N u w < 4)
    {s : Finset ℝ} (hs : s.Nonempty)
    (hmem : candidate B N u w ∈ s) :
    armBest s hs < 4 :=
  armBest_lt_four_of_mem hs hmem h4

end B17ArmMatching

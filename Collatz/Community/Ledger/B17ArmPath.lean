import Mathlib
import Collatz.Community.Ledger.B17ArmVisited

/-! B17 arm matching step 4 (delegate lean-514db225444d, lean-h).
Abstract backward-word path lemma: if every step of a word from
a visited node is legitimate in the C sense (parent `u % 3 != 0`,
`f <= 20` with parity forced by `u % 3`, exact divisions
`3*xChild + 1 = u * 2^(f+1)` and `3*yChild = v * 2^(f+1)`,
child `x > 0` and child visit bounds), then the endpoint of the
word is visited at depth `d + word.length`, provided that depth
stays within the C cap 10.

The C safe-prune guards are derived, not assumed: exactness
gives `2*u - 1 <= 3*xChild` and `2*v - 2 <= 3*yChild`, so the
child visit bounds imply `C*(2u-1) <= 12*B` and
`C*(2v-2) <= 12*N`.

Guards: the per-step hypotheses for the 58 table rows (uniform
in `t` and `S`, via identPath at `t = 0` plus affinity/slope
bounds) are NOT discharged here; c1 <= 3 is not established
until they are. -/

namespace B17ArmMatching

/-- Endpoint of the `y`-coordinate backward word. -/
def backY (v : Nat) (word : List Nat) : Nat :=
  word.foldl (fun v f => yChild v f) v

/-- Per-step legitimacy of a backward word from `(u, v)` for
bounds `(B, N)`, in the exact C sense minus the prune guards
(which follow from exactness + child bounds, see below). -/
def PathOk (B N : Nat) : Nat → Nat → List Nat → Prop
  | _, _, [] => True
  | u, v, f :: rest =>
      u % 3 ≠ 0 ∧ f ≤ 20 ∧
      f % 2 = (if u % 3 = 2 then 0 else 1) ∧
      3 * xChild u f + 1 = u * 2 ^ (f + 1) ∧
      3 * yChild v f = v * 2 ^ (f + 1) ∧
      0 < xChild u f ∧
      visitBound B N (xChild u f) (yChild v f) ∧
      PathOk B N (xChild u f) (yChild v f) rest

theorem pruneB_of_exact {B u f : Nat}
    (hexact : 3 * xChild u f + 1 = u * 2 ^ (f + 1))
    (hbound : C * xChild u f ≤ 4 * B) :
    C * (2 * u - 1) ≤ 12 * B := by
  have hpow : 2 ≤ 2 ^ (f + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (f + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : 2 * u - 1 ≤ 3 * xChild u f := by
    have h1 : u * 2 ≤ u * 2 ^ (f + 1) :=
      Nat.mul_le_mul_left u hpow
    omega
  calc C * (2 * u - 1) ≤ C * (3 * xChild u f) :=
        Nat.mul_le_mul_left C hle
    _ = 3 * (C * xChild u f) := by ring
    _ ≤ 3 * (4 * B) := by omega
    _ = 12 * B := by ring

theorem pruneN_of_exact {N v f : Nat}
    (hexact : 3 * yChild v f = v * 2 ^ (f + 1))
    (hbound : C * yChild v f ≤ 4 * N) :
    C * (2 * v - 2) ≤ 12 * N := by
  have hpow : 2 ≤ 2 ^ (f + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (f + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : 2 * v - 2 ≤ 3 * yChild v f := by
    have h1 : v * 2 ≤ v * 2 ^ (f + 1) :=
      Nat.mul_le_mul_left v hpow
    omega
  calc C * (2 * v - 2) ≤ C * (3 * yChild v f) :=
        Nat.mul_le_mul_left C hle
    _ = 3 * (C * yChild v f) := by ring
    _ ≤ 3 * (4 * N) := by omega
    _ = 12 * N := by ring

/-- A legitimate backward word from a visited node ends at a
visited node, at depth increased by the word length. The
endpoint `x`-coordinate is `B17StrataTable.back u word` once
`xChild u f = (u * 2^(f+1) - 1) / 3` is unfolded
(`Nat.shiftLeft_eq`); stated here with the fold form. -/
theorem visited_path {B N a m : Nat} :
    ∀ (word : List Nat) {d u v : Nat},
      Visited B N a m d u v → d + word.length ≤ 10 →
      PathOk B N u v word →
      Visited B N a m (d + word.length)
        (word.foldl (fun u f => xChild u f) u) (backY v word) := by
  intro word
  induction word with
  | nil =>
      intro d u v h _ _
      simpa [backY] using h
  | cons f rest ih =>
      intro d u v h hdepth hpath
      simp only [PathOk] at hpath
      obtain ⟨hmod, hf, hfpar, hexactX, hexactY, hx, hbound,
        hrest⟩ := hpath
      have hd : d < 10 := by
        simp only [List.length_cons] at hdepth
        omega
      have hchild : Visited B N a m (d + 1)
          (xChild u f) (yChild v f) :=
        Visited.child h hd hmod
          (pruneB_of_exact hexactX hbound.1)
          (pruneN_of_exact hexactY hbound.2)
          hf hfpar hx hbound
      have hdepth' : d + 1 + rest.length ≤ 10 := by
        simp only [List.length_cons] at hdepth
        omega
      have hend := ih hchild hdepth' hrest
      have hlen : d + (f :: rest).length
          = d + 1 + rest.length := by
        simp [List.length_cons]; omega
      rw [hlen]
      simpa [backY, List.foldl_cons] using hend

end B17ArmMatching

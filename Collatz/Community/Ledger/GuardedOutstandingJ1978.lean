set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1978.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1978, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1978 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1978.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1978

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 1978: u = 0 + 1978*2 = 3956, B = 2278738, arrivals 137/91. -/
theorem cell0_arrivals :
    iter 137 2278738 = 1 ∧ iter 91 20508641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2278738 ↔ P 20508641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 2278738 = iter 136 20508641 := by
  decide +kernel
/-- Cell 1 at j = 1978: u = 1 + 1978*4 = 7913, B = 4557970, arrivals 173/230. -/
theorem cell1_arrivals :
    iter 173 4557970 = 1 ∧ iter 230 41021729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4557970 ↔ P 41021729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4557970 ≠ iter k 41021729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1978: u = 7 + 1978*8 = 15831, B = 9118738, arrivals 58/166. -/
theorem cell2_arrivals :
    iter 58 9118738 = 1 ∧ iter 166 82068641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9118738 ↔ P 82068641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 165, value 2. -/
theorem cell2_meet : iter 165 9118738 = iter 165 82068641 := by
  decide +kernel
/-- Cell 3 at j = 1978: u = 11 + 1978*16 = 31659, B = 18235666, arrivals 148/91. -/
theorem cell3_arrivals :
    iter 148 18235666 = 1 ∧ iter 91 164120993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18235666 ↔ P 164120993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18235666 ≠ iter k 164120993 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1978: u = 19 + 1978*32 = 63315, B = 36469522, arrivals 60/160. -/
theorem cell4_arrivals :
    iter 60 36469522 = 1 ∧ iter 160 328225697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36469522 ↔ P 328225697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 36469522 = iter 159 328225697 := by
  decide +kernel
/-- Cell 5 at j = 1978: u = 3 + 1978*64 = 126595, B = 72918802, arrivals 96/196. -/
theorem cell5_arrivals :
    iter 96 72918802 = 1 ∧ iter 196 656269217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72918802 ↔ P 656269217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 195, value 2. -/
theorem cell5_meet : iter 195 72918802 = iter 195 656269217 := by
  decide +kernel
/-- Cell 6 at j = 1978: u = 99 + 1978*128 = 253283, B = 145891090, arrivals 170/170. -/
theorem cell6_arrivals :
    iter 170 145891090 = 1 ∧ iter 170 1313019809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145891090 ↔ P 1313019809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 104, value 47. -/
theorem cell6_meet : iter 104 145891090 = iter 104 1313019809 := by
  decide +kernel
/-- Cell 7 at j = 1978: u = 35 + 1978*256 = 506403, B = 291688210, arrivals 190/147. -/
theorem cell7_arrivals :
    iter 190 291688210 = 1 ∧ iter 147 2625193889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291688210 ↔ P 2625193889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 291688210 ≠ iter k 2625193889 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1978: u = 419 + 1978*512 = 1013155, B = 583577362, arrivals 134/172. -/
theorem cell8_arrivals :
    iter 134 583577362 = 1 ∧ iter 172 5252196257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583577362 ↔ P 5252196257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 171, value 2. -/
theorem cell8_meet : iter 171 583577362 = iter 171 5252196257 := by
  decide +kernel
/-- Cell 9 at j = 1978: u = 675 + 1978*1024 = 2026147, B = 1167060754, arrivals 173/135. -/
theorem cell9_arrivals :
    iter 173 1167060754 = 1 ∧ iter 135 10503546785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1167060754 ↔ P 10503546785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 172, value 2. -/
theorem cell9_meet : iter 172 1167060754 = iter 172 10503546785 := by
  decide +kernel
/-- Cell 10 at j = 1978: u = 163 + 1978*2048 = 4051107, B = 2333437714, arrivals 136/239. -/
theorem cell10_arrivals :
    iter 136 2333437714 = 1 ∧ iter 239 21000939425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2333437714 ↔ P 21000939425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2333437714 ≠ iter k 21000939425 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1978: u = 1187 + 1978*4096 = 8103075, B = 4667371282, arrivals 99/99. -/
theorem cell11_arrivals :
    iter 99 4667371282 = 1 ∧ iter 99 42006341537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4667371282 ↔ P 42006341537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 1644581. -/
theorem cell11_meet : iter 40 4667371282 = iter 40 42006341537 := by
  decide +kernel
/-- Cell 12 at j = 1978: u = 7331 + 1978*8192 = 16211107, B = 9337597714, arrivals 176/222. -/
theorem cell12_arrivals :
    iter 176 9337597714 = 1 ∧ iter 222 84038379425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9337597714 ↔ P 84038379425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 221, value 2. -/
theorem cell12_meet : iter 221 9337597714 = iter 221 84038379425 := by
  decide +kernel
/-- Cell 13 at j = 1978: u = 3235 + 1978*16384 = 32410787, B = 18668613394, arrivals 85/196. -/
theorem cell13_arrivals :
    iter 85 18668613394 = 1 ∧ iter 196 168017520545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18668613394 ↔ P 168017520545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18668613394 ≠ iter k 168017520545 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1978: u = 11427 + 1978*32768 = 64826531, B = 37340081938, arrivals 105/140. -/
theorem cell14_arrivals :
    iter 105 37340081938 = 1 ∧ iter 140 336060737441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37340081938 ↔ P 336060737441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37340081938 ≠ iter k 336060737441 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1978: u = 27811 + 1978*131072 = 259288227, B = 149350018834, arrivals 145/156. -/
theorem cell16_arrivals :
    iter 145 149350018834 = 1 ∧ iter 156 1344150169505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149350018834 ↔ P 1344150169505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 149350018834 ≠ iter k 1344150169505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1978: u = 224419 + 1978*262144 = 518745251, B = 298797264658, arrivals 143/143. -/
theorem cell17_arrivals :
    iter 143 298797264658 = 1 ∧ iter 143 2689175381921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298797264658 ↔ P 2689175381921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 11. -/
theorem cell17_meet : iter 133 298797264658 = iter 133 2689175381921 := by
  decide +kernel
/-- Cell 18 at j = 1978: u = 93347 + 1978*524288 = 1037135011, B = 597389766418, arrivals 190/144. -/
theorem cell18_arrivals :
    iter 190 597389766418 = 1 ∧ iter 144 5376507897761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597389766418 ↔ P 5376507897761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 597389766418 = iter 189 5376507897761 := by
  decide +kernel
/-- Cell 28 at j = 1978: u = 409824419 + 1978*452984832 = 896413822115, B = 516334361538322, arrivals 163/233. -/
theorem cell28_arrivals :
    iter 163 516334361538322 = 1 ∧ iter 233 4647009253844897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516334361538322 ↔ P 4647009253844897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 516334361538322 = iter 232 4647009253844897 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1978: [1, 3, 7, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4557970 ≠ iter k 41021729 ∧
    iter k 18235666 ≠ iter k 164120993 ∧
    iter k 291688210 ≠ iter k 2625193889 ∧
    iter k 2333437714 ≠ iter k 21000939425 ∧
    iter k 18668613394 ≠ iter k 168017520545 ∧
    iter k 37340081938 ≠ iter k 336060737441 ∧
    iter k 149350018834 ≠ iter k 1344150169505 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1978

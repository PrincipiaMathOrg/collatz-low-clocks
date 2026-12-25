set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 860.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 860, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 860 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 860.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ860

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










/-- Cell 0 at j = 860: u = 0 + 860*2 = 1720, B = 990802, arrivals 139/109. -/
theorem cell0_arrivals :
    iter 139 990802 = 1 ∧ iter 109 8917217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990802 ↔ P 8917217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 990802 = iter 138 8917217 := by
  decide +kernel
/-- Cell 1 at j = 860: u = 1 + 860*4 = 3441, B = 1982098, arrivals 140/113. -/
theorem cell1_arrivals :
    iter 140 1982098 = 1 ∧ iter 113 17838881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1982098 ↔ P 17838881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1982098 ≠ iter k 17838881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 860: u = 7 + 860*8 = 6887, B = 3966994, arrivals 141/141. -/
theorem cell2_arrivals :
    iter 141 3966994 = 1 ∧ iter 141 35702945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3966994 ↔ P 35702945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 8957. -/
theorem cell2_meet : iter 50 3966994 = iter 50 35702945 := by
  decide +kernel
/-- Cell 3 at j = 860: u = 11 + 860*16 = 13771, B = 7932178, arrivals 115/115. -/
theorem cell3_arrivals :
    iter 115 7932178 = 1 ∧ iter 115 71389601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7932178 ↔ P 71389601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 1742618. -/
theorem cell3_meet : iter 64 7932178 = iter 64 71389601 := by
  decide +kernel
/-- Cell 4 at j = 860: u = 19 + 860*32 = 27539, B = 15862546, arrivals 67/116. -/
theorem cell4_arrivals :
    iter 67 15862546 = 1 ∧ iter 116 142762913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15862546 ↔ P 142762913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15862546 ≠ iter k 142762913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 860: u = 3 + 860*64 = 55043, B = 31704850, arrivals 117/114. -/
theorem cell5_arrivals :
    iter 117 31704850 = 1 ∧ iter 114 285343649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31704850 ↔ P 285343649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 31704850 ≠ iter k 285343649 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 860: u = 99 + 860*128 = 110179, B = 63463186, arrivals 191/99. -/
theorem cell6_arrivals :
    iter 191 63463186 = 1 ∧ iter 99 571168673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63463186 ↔ P 571168673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 63463186 = iter 190 571168673 := by
  decide +kernel
/-- Cell 7 at j = 860: u = 35 + 860*256 = 220195, B = 126832402, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 126832402 = 1 ∧ iter 146 1141491617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126832402 ↔ P 1141491617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12697562. -/
theorem cell7_meet : iter 16 126832402 = iter 16 1141491617 := by
  decide +kernel
/-- Cell 8 at j = 860: u = 419 + 860*512 = 440739, B = 253865746, arrivals 193/120. -/
theorem cell8_arrivals :
    iter 193 253865746 = 1 ∧ iter 120 2284791713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253865746 ↔ P 2284791713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 253865746 ≠ iter k 2284791713 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 860: u = 675 + 860*1024 = 881315, B = 507637522, arrivals 186/186. -/
theorem cell9_arrivals :
    iter 186 507637522 = 1 ∧ iter 186 4568737697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507637522 ↔ P 4568737697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 8040053. -/
theorem cell9_meet : iter 25 507637522 = iter 25 4568737697 := by
  decide +kernel
/-- Cell 10 at j = 860: u = 163 + 860*2048 = 1761443, B = 1014591250, arrivals 73/222. -/
theorem cell10_arrivals :
    iter 73 1014591250 = 1 ∧ iter 222 9131321249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014591250 ↔ P 9131321249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1014591250 ≠ iter k 9131321249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 860: u = 1187 + 860*4096 = 3523747, B = 2029678354, arrivals 196/177. -/
theorem cell11_arrivals :
    iter 196 2029678354 = 1 ∧ iter 177 18267105185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2029678354 ↔ P 18267105185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2029678354 ≠ iter k 18267105185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 860: u = 7331 + 860*8192 = 7052451, B = 4062211858, arrivals 151/124. -/
theorem cell12_arrivals :
    iter 151 4062211858 = 1 ∧ iter 124 36559906721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4062211858 ↔ P 36559906721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4062211858 ≠ iter k 36559906721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 860: u = 3235 + 860*16384 = 14093475, B = 8117841682, arrivals 198/217. -/
theorem cell13_arrivals :
    iter 198 8117841682 = 1 ∧ iter 217 73060575137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8117841682 ↔ P 73060575137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8117841682 ≠ iter k 73060575137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 860: u = 11427 + 860*32768 = 28191907, B = 16238538514, arrivals 126/180. -/
theorem cell14_arrivals :
    iter 126 16238538514 = 1 ∧ iter 180 146146846625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16238538514 ↔ P 146146846625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 2. -/
theorem cell14_meet : iter 179 16238538514 = iter 179 146146846625 := by
  decide +kernel
/-- Cell 16 at j = 860: u = 27811 + 860*131072 = 112749731, B = 64943845138, arrivals 201/201. -/
theorem cell16_arrivals :
    iter 201 64943845138 = 1 ∧ iter 201 584494606241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64943845138 ↔ P 584494606241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 205950701. -/
theorem cell16_meet : iter 40 64943845138 = iter 40 584494606241 := by
  decide +kernel
/-- Cell 17 at j = 860: u = 224419 + 860*262144 = 225668259, B = 129984917266, arrivals 129/164. -/
theorem cell17_arrivals :
    iter 129 129984917266 = 1 ∧ iter 164 1169864255393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129984917266 ↔ P 1169864255393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 129984917266 ≠ iter k 1169864255393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 860: u = 93347 + 860*524288 = 450981027, B = 259765071634, arrivals 203/287. -/
theorem cell18_arrivals :
    iter 203 259765071634 = 1 ∧ iter 287 2337885644705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259765071634 ↔ P 2337885644705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 286, value 2. -/
theorem cell18_meet : iter 286 259765071634 = iter 286 2337885644705 := by
  decide +kernel
/-- Cell 28 at j = 860: u = 409824419 + 860*452984832 = 389976779939, B = 224626625244946, arrivals 376/254. -/
theorem cell28_arrivals :
    iter 376 224626625244946 = 1 ∧ iter 254 2021639627204513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224626625244946 ↔ P 2021639627204513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 375, value 2. -/
theorem cell28_meet : iter 375 224626625244946 = iter 375 2021639627204513 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 860: [1, 4, 5, 8, 10, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1982098 ≠ iter k 17838881 ∧
    iter k 15862546 ≠ iter k 142762913 ∧
    iter k 31704850 ≠ iter k 285343649 ∧
    iter k 253865746 ≠ iter k 2284791713 ∧
    iter k 1014591250 ≠ iter k 9131321249 ∧
    iter k 2029678354 ≠ iter k 18267105185 ∧
    iter k 4062211858 ≠ iter k 36559906721 ∧
    iter k 8117841682 ≠ iter k 73060575137 ∧
    iter k 129984917266 ≠ iter k 1169864255393 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ860

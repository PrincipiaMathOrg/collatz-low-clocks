set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 972.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 972, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 972 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 972.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ972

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










/-- Cell 0 at j = 972: u = 0 + 972*2 = 1944, B = 1119826, arrivals 117/79. -/
theorem cell0_arrivals :
    iter 117 1119826 = 1 ∧ iter 79 10078433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1119826 ↔ P 10078433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 1119826 = iter 116 10078433 := by
  decide +kernel
/-- Cell 1 at j = 972: u = 1 + 972*4 = 3889, B = 2240146, arrivals 80/240. -/
theorem cell1_arrivals :
    iter 80 2240146 = 1 ∧ iter 240 20161313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2240146 ↔ P 20161313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 239, value 2. -/
theorem cell1_meet : iter 239 2240146 = iter 239 20161313 := by
  decide +kernel
/-- Cell 2 at j = 972: u = 7 + 972*8 = 7783, B = 4483090, arrivals 92/165. -/
theorem cell2_arrivals :
    iter 92 4483090 = 1 ∧ iter 165 40347809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4483090 ↔ P 40347809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4483090 ≠ iter k 40347809 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 972: u = 11 + 972*16 = 15563, B = 8964370, arrivals 120/166. -/
theorem cell3_arrivals :
    iter 120 8964370 = 1 ∧ iter 166 80679329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8964370 ↔ P 80679329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 8964370 = iter 165 80679329 := by
  decide +kernel
/-- Cell 4 at j = 972: u = 19 + 972*32 = 31123, B = 17926930, arrivals 186/186. -/
theorem cell4_arrivals :
    iter 186 17926930 = 1 ∧ iter 186 161342369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17926930 ↔ P 161342369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 1135721. -/
theorem cell4_meet : iter 23 17926930 = iter 23 161342369 := by
  decide +kernel
/-- Cell 5 at j = 972: u = 3 + 972*64 = 62211, B = 35833618, arrivals 114/84. -/
theorem cell5_arrivals :
    iter 114 35833618 = 1 ∧ iter 84 322502561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35833618 ↔ P 322502561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 113, value 2. -/
theorem cell5_meet : iter 113 35833618 = iter 113 322502561 := by
  decide +kernel
/-- Cell 6 at j = 972: u = 99 + 972*128 = 124515, B = 71720722, arrivals 85/50. -/
theorem cell6_arrivals :
    iter 85 71720722 = 1 ∧ iter 50 645486497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71720722 ↔ P 645486497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 71720722 ≠ iter k 645486497 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 972: u = 35 + 972*256 = 248867, B = 143347474, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 143347474 = 1 ∧ iter 143 1290127265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143347474 ↔ P 1290127265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14350934. -/
theorem cell7_meet : iter 16 143347474 = iter 16 1290127265 := by
  decide +kernel
/-- Cell 8 at j = 972: u = 419 + 972*512 = 498083, B = 286895890, arrivals 87/98. -/
theorem cell8_arrivals :
    iter 87 286895890 = 1 ∧ iter 98 2582063009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286895890 ↔ P 2582063009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 286895890 ≠ iter k 2582063009 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 972: u = 675 + 972*1024 = 996003, B = 573697810, arrivals 172/115. -/
theorem cell9_arrivals :
    iter 172 573697810 = 1 ∧ iter 115 5163280289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573697810 ↔ P 5163280289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 573697810 ≠ iter k 5163280289 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 972: u = 163 + 972*2048 = 1990819, B = 1146711826, arrivals 108/173. -/
theorem cell10_arrivals :
    iter 108 1146711826 = 1 ∧ iter 173 10320406433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1146711826 ↔ P 10320406433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1146711826 ≠ iter k 10320406433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 972: u = 1187 + 972*4096 = 3982499, B = 2293919506, arrivals 193/193. -/
theorem cell11_arrivals :
    iter 193 2293919506 = 1 ∧ iter 193 20645275553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2293919506 ↔ P 20645275553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 89, value 98540. -/
theorem cell11_meet : iter 89 2293919506 = iter 89 20645275553 := by
  decide +kernel
/-- Cell 12 at j = 972: u = 7331 + 972*8192 = 7969955, B = 4590694162, arrivals 175/270. -/
theorem cell12_arrivals :
    iter 175 4590694162 = 1 ∧ iter 270 41316247457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4590694162 ↔ P 41316247457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4590694162 ≠ iter k 41316247457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 972: u = 3235 + 972*16384 = 15928483, B = 9174806290, arrivals 119/271. -/
theorem cell13_arrivals :
    iter 119 9174806290 = 1 ∧ iter 271 82573256609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9174806290 ↔ P 82573256609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 270, value 2. -/
theorem cell13_meet : iter 270 9174806290 = iter 270 82573256609 := by
  decide +kernel
/-- Cell 14 at j = 972: u = 11427 + 972*32768 = 31861923, B = 18352467730, arrivals 123/242. -/
theorem cell14_arrivals :
    iter 123 18352467730 = 1 ∧ iter 242 165172209569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18352467730 ↔ P 165172209569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18352467730 ≠ iter k 165172209569 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 972: u = 27811 + 972*131072 = 127429795, B = 73399562002, arrivals 179/255. -/
theorem cell16_arrivals :
    iter 179 73399562002 = 1 ∧ iter 255 660596058017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73399562002 ↔ P 660596058017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 254, value 2. -/
theorem cell16_meet : iter 254 73399562002 = iter 254 660596058017 := by
  decide +kernel
/-- Cell 17 at j = 972: u = 224419 + 972*262144 = 255028387, B = 146896350994, arrivals 180/275. -/
theorem cell17_arrivals :
    iter 180 146896350994 = 1 ∧ iter 275 1322067158945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146896350994 ↔ P 1322067158945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 146896350994 ≠ iter k 1322067158945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 972: u = 93347 + 972*524288 = 509701283, B = 293587939090, arrivals 176/208. -/
theorem cell18_arrivals :
    iter 176 293587939090 = 1 ∧ iter 208 2642291451809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293587939090 ↔ P 2642291451809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 293587939090 = iter 207 2642291451809 := by
  decide +kernel
/-- Cell 28 at j = 972: u = 409824419 + 972*452984832 = 440711081123, B = 253849582726930, arrivals 262/262. -/
theorem cell28_arrivals :
    iter 262 253849582726930 = 1 ∧ iter 262 2284646244542369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253849582726930 ↔ P 2284646244542369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 25156588358. -/
theorem cell28_meet : iter 45 253849582726930 = iter 45 2284646244542369 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 972: [2, 6, 8, 9, 10, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4483090 ≠ iter k 40347809 ∧
    iter k 71720722 ≠ iter k 645486497 ∧
    iter k 286895890 ≠ iter k 2582063009 ∧
    iter k 573697810 ≠ iter k 5163280289 ∧
    iter k 1146711826 ≠ iter k 10320406433 ∧
    iter k 4590694162 ≠ iter k 41316247457 ∧
    iter k 18352467730 ≠ iter k 165172209569 ∧
    iter k 146896350994 ≠ iter k 1322067158945 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ972

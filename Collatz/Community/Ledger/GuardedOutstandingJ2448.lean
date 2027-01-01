set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2448.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2448, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2448 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2448.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2448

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










/-- Cell 0 at j = 2448: u = 0 + 2448*2 = 4896, B = 2820178, arrivals 139/74. -/
theorem cell0_arrivals :
    iter 139 2820178 = 1 ∧ iter 74 25381601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2820178 ↔ P 25381601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2820178 ≠ iter k 25381601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2448: u = 1 + 2448*4 = 9793, B = 5640850, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 5640850 = 1 ∧ iter 75 50767649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5640850 ↔ P 50767649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 134012. -/
theorem cell1_meet : iter 26 5640850 = iter 26 50767649 := by
  decide +kernel
/-- Cell 2 at j = 2448: u = 7 + 2448*8 = 19591, B = 11284498, arrivals 122/122. -/
theorem cell2_arrivals :
    iter 122 11284498 = 1 ∧ iter 122 101560481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11284498 ↔ P 101560481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 67, value 34445. -/
theorem cell2_meet : iter 67 11284498 = iter 67 101560481 := by
  decide +kernel
/-- Cell 3 at j = 2448: u = 11 + 2448*16 = 39179, B = 22567186, arrivals 123/61. -/
theorem cell3_arrivals :
    iter 123 22567186 = 1 ∧ iter 61 203104673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22567186 ↔ P 203104673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 22567186 = iter 122 203104673 := by
  decide +kernel
/-- Cell 4 at j = 2448: u = 19 + 2448*32 = 78355, B = 45132562, arrivals 181/181. -/
theorem cell4_arrivals :
    iter 181 45132562 = 1 ∧ iter 181 406193057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45132562 ↔ P 406193057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 714818. -/
theorem cell4_meet : iter 25 45132562 = iter 25 406193057 := by
  decide +kernel
/-- Cell 5 at j = 2448: u = 3 + 2448*64 = 156675, B = 90244882, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 90244882 = 1 ∧ iter 144 812203937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90244882 ↔ P 812203937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 4287944. -/
theorem cell5_meet : iter 25 90244882 = iter 25 812203937 := by
  decide +kernel
/-- Cell 6 at j = 2448: u = 99 + 2448*128 = 313443, B = 180543250, arrivals 126/164. -/
theorem cell6_arrivals :
    iter 126 180543250 = 1 ∧ iter 164 1624889249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180543250 ↔ P 1624889249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 180543250 = iter 163 1624889249 := by
  decide +kernel
/-- Cell 7 at j = 2448: u = 35 + 2448*256 = 626723, B = 360992530, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 360992530 = 1 ∧ iter 127 3248932769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360992530 ↔ P 3248932769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36140015. -/
theorem cell7_meet : iter 16 360992530 = iter 16 3248932769 := by
  decide +kernel
/-- Cell 8 at j = 2448: u = 419 + 2448*512 = 1253795, B = 722186002, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 722186002 = 1 ∧ iter 128 6499674017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722186002 ↔ P 6499674017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 54225110. -/
theorem cell8_meet : iter 18 722186002 = iter 18 6499674017 := by
  decide +kernel
/-- Cell 9 at j = 2448: u = 675 + 2448*1024 = 2507427, B = 1444278034, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1444278034 = 1 ∧ iter 129 12998502305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1444278034 ↔ P 12998502305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 143129. -/
theorem cell9_meet : iter 45 1444278034 = iter 45 12998502305 := by
  decide +kernel
/-- Cell 10 at j = 2448: u = 163 + 2448*2048 = 5013667, B = 2887872274, arrivals 149/130. -/
theorem cell10_arrivals :
    iter 149 2887872274 = 1 ∧ iter 130 25990850465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2887872274 ↔ P 25990850465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2887872274 ≠ iter k 25990850465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2448: u = 1187 + 2448*4096 = 10028195, B = 5776240402, arrivals 85/131. -/
theorem cell11_arrivals :
    iter 85 5776240402 = 1 ∧ iter 131 51986163617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5776240402 ↔ P 51986163617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 130, value 2. -/
theorem cell11_meet : iter 130 5776240402 = iter 130 51986163617 := by
  decide +kernel
/-- Cell 12 at j = 2448: u = 7331 + 2448*8192 = 20061347, B = 11555335954, arrivals 132/170. -/
theorem cell12_arrivals :
    iter 132 11555335954 = 1 ∧ iter 170 103998023585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11555335954 ↔ P 103998023585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 169, value 2. -/
theorem cell12_meet : iter 169 11555335954 = iter 169 103998023585 := by
  decide +kernel
/-- Cell 13 at j = 2448: u = 3235 + 2448*16384 = 40111267, B = 23104089874, arrivals 125/171. -/
theorem cell13_arrivals :
    iter 125 23104089874 = 1 ∧ iter 171 207936808865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23104089874 ↔ P 207936808865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 2. -/
theorem cell13_meet : iter 170 23104089874 = iter 170 207936808865 := by
  decide +kernel
/-- Cell 14 at j = 2448: u = 11427 + 2448*32768 = 80227491, B = 46211034898, arrivals 153/134. -/
theorem cell14_arrivals :
    iter 153 46211034898 = 1 ∧ iter 134 415899314081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46211034898 ↔ P 415899314081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46211034898 ≠ iter k 415899314081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2448: u = 27811 + 2448*131072 = 320892067, B = 184833830674, arrivals 204/136. -/
theorem cell16_arrivals :
    iter 204 184833830674 = 1 ∧ iter 136 1663504476065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184833830674 ↔ P 1663504476065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 184833830674 = iter 203 1663504476065 := by
  decide +kernel
/-- Cell 17 at j = 2448: u = 224419 + 2448*262144 = 641952931, B = 369764888338, arrivals 137/194. -/
theorem cell17_arrivals :
    iter 137 369764888338 = 1 ∧ iter 194 3327883995041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369764888338 ↔ P 3327883995041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 369764888338 ≠ iter k 3327883995041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2448: u = 93347 + 2448*524288 = 1283550371, B = 739325013778, arrivals 214/176. -/
theorem cell18_arrivals :
    iter 214 739325013778 = 1 ∧ iter 176 6653925124001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739325013778 ↔ P 6653925124001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 739325013778 = iter 213 6653925124001 := by
  decide +kernel
/-- Cell 28 at j = 2448: u = 409824419 + 2448*452984832 = 1109316693155, B = 638966415257362, arrivals 181/181. -/
theorem cell28_arrivals :
    iter 181 638966415257362 = 1 ∧ iter 181 5750697737316257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638966415257362 ↔ P 5750697737316257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 153, value 1262. -/
theorem cell28_meet : iter 153 638966415257362 = iter 153 5750697737316257 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2448: [0, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2820178 ≠ iter k 25381601 ∧
    iter k 2887872274 ≠ iter k 25990850465 ∧
    iter k 46211034898 ≠ iter k 415899314081 ∧
    iter k 369764888338 ≠ iter k 3327883995041 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2448

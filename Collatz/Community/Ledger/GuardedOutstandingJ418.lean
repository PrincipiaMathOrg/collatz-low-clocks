set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 418.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 418, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 418 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 418.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ418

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










/-- Cell 0 at j = 418: u = 0 + 418*2 = 836, B = 481618, arrivals 81/119. -/
theorem cell0_arrivals :
    iter 81 481618 = 1 ∧ iter 119 4334561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481618 ↔ P 4334561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 481618 = iter 118 4334561 := by
  decide +kernel
/-- Cell 1 at j = 418: u = 1 + 418*4 = 1673, B = 963730, arrivals 112/39. -/
theorem cell1_arrivals :
    iter 112 963730 = 1 ∧ iter 39 8673569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 963730 ↔ P 8673569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 963730 ≠ iter k 8673569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 418: u = 7 + 418*8 = 3351, B = 1930258, arrivals 75/83. -/
theorem cell2_arrivals :
    iter 75 1930258 = 1 ∧ iter 83 17372321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1930258 ↔ P 17372321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 2. -/
theorem cell2_meet : iter 82 1930258 = iter 82 17372321 := by
  decide +kernel
/-- Cell 3 at j = 418: u = 11 + 418*16 = 6699, B = 3858706, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 3858706 = 1 ∧ iter 149 34728353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3858706 ↔ P 34728353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 174035. -/
theorem cell3_meet : iter 33 3858706 = iter 33 34728353 := by
  decide +kernel
/-- Cell 4 at j = 418: u = 19 + 418*32 = 13395, B = 7715602, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 7715602 = 1 ∧ iter 142 69440417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7715602 ↔ P 69440417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 76, value 47. -/
theorem cell4_meet : iter 76 7715602 = iter 76 69440417 := by
  decide +kernel
/-- Cell 5 at j = 418: u = 3 + 418*64 = 26755, B = 15410962, arrivals 86/86. -/
theorem cell5_arrivals :
    iter 86 15410962 = 1 ∧ iter 86 138698657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15410962 ↔ P 138698657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 2928980. -/
theorem cell5_meet : iter 23 15410962 = iter 23 138698657 := by
  decide +kernel
/-- Cell 6 at j = 418: u = 99 + 418*128 = 53603, B = 30875410, arrivals 182/109. -/
theorem cell6_arrivals :
    iter 182 30875410 = 1 ∧ iter 109 277878689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30875410 ↔ P 277878689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 30875410 ≠ iter k 277878689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 418: u = 35 + 418*256 = 107043, B = 61656850, arrivals 156/107. -/
theorem cell7_arrivals :
    iter 156 61656850 = 1 ∧ iter 107 554911649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61656850 ↔ P 554911649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 61656850 ≠ iter k 554911649 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 418: u = 419 + 418*512 = 214435, B = 123514642, arrivals 127/89. -/
theorem cell8_arrivals :
    iter 127 123514642 = 1 ∧ iter 89 1111631777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123514642 ↔ P 1111631777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 123514642 = iter 126 1111631777 := by
  decide +kernel
/-- Cell 9 at j = 418: u = 675 + 418*1024 = 428707, B = 246935314, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 246935314 = 1 ∧ iter 128 2222417825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246935314 ↔ P 2222417825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 261029. -/
theorem cell9_meet : iter 40 246935314 = iter 40 2222417825 := by
  decide +kernel
/-- Cell 10 at j = 418: u = 163 + 418*2048 = 856227, B = 493186834, arrivals 110/186. -/
theorem cell10_arrivals :
    iter 110 493186834 = 1 ∧ iter 186 4438681505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493186834 ↔ P 4438681505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 493186834 = iter 185 4438681505 := by
  decide +kernel
/-- Cell 11 at j = 418: u = 1187 + 418*4096 = 1713315, B = 986869522, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 986869522 = 1 ∧ iter 111 8881825697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986869522 ↔ P 8881825697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 4395998. -/
theorem cell11_meet : iter 30 986869522 = iter 30 8881825697 := by
  decide +kernel
/-- Cell 12 at j = 418: u = 7331 + 418*8192 = 3431587, B = 1976594194, arrivals 93/150. -/
theorem cell12_arrivals :
    iter 93 1976594194 = 1 ∧ iter 150 17789347745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1976594194 ↔ P 17789347745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1976594194 ≠ iter k 17789347745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 418: u = 3235 + 418*16384 = 6851747, B = 3946606354, arrivals 162/146. -/
theorem cell13_arrivals :
    iter 162 3946606354 = 1 ∧ iter 146 35519457185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3946606354 ↔ P 35519457185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 3946606354 = iter 161 35519457185 := by
  decide +kernel
/-- Cell 14 at j = 418: u = 11427 + 418*32768 = 13708451, B = 7896067858, arrivals 198/114. -/
theorem cell14_arrivals :
    iter 198 7896067858 = 1 ∧ iter 114 71064610721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7896067858 ↔ P 71064610721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 7896067858 = iter 197 71064610721 := by
  decide +kernel
/-- Cell 16 at j = 418: u = 27811 + 418*131072 = 54815907, B = 31573962514, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 31573962514 = 1 ∧ iter 135 284165662625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31573962514 ↔ P 284165662625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 534014552. -/
theorem cell16_meet : iter 36 31573962514 = iter 36 284165662625 := by
  decide +kernel
/-- Cell 17 at j = 418: u = 224419 + 418*262144 = 109800611, B = 63245152018, arrivals 174/182. -/
theorem cell17_arrivals :
    iter 174 63245152018 = 1 ∧ iter 182 569206368161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63245152018 ↔ P 569206368161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 63245152018 = iter 181 569206368161 := by
  decide +kernel
/-- Cell 18 at j = 418: u = 93347 + 418*524288 = 219245731, B = 126285541138, arrivals 235/259. -/
theorem cell18_arrivals :
    iter 235 126285541138 = 1 ∧ iter 259 1136569870241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126285541138 ↔ P 1136569870241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 126285541138 = iter 258 1136569870241 := by
  decide +kernel
/-- Cell 28 at j = 418: u = 409824419 + 418*452984832 = 189757484195, B = 109300310896402, arrivals 226/199. -/
theorem cell28_arrivals :
    iter 226 109300310896402 = 1 ∧ iter 199 983702798067617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109300310896402 ↔ P 983702798067617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 109300310896402 ≠ iter k 983702798067617 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 418: [1, 6, 7, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 963730 ≠ iter k 8673569 ∧
    iter k 30875410 ≠ iter k 277878689 ∧
    iter k 61656850 ≠ iter k 554911649 ∧
    iter k 1976594194 ≠ iter k 17789347745 ∧
    iter k 109300310896402 ≠ iter k 983702798067617 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ418

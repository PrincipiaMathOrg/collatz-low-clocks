set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1577.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1577, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1577 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1577.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1577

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










/-- Cell 0 at j = 1577: u = 0 + 1577*2 = 3154, B = 1816786, arrivals 113/235. -/
theorem cell0_arrivals :
    iter 113 1816786 = 1 ∧ iter 235 16351073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1816786 ↔ P 16351073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 234, value 2. -/
theorem cell0_meet : iter 234 1816786 = iter 234 16351073 := by
  decide +kernel
/-- Cell 1 at j = 1577: u = 1 + 1577*4 = 6309, B = 3634066, arrivals 106/114. -/
theorem cell1_arrivals :
    iter 106 3634066 = 1 ∧ iter 114 32706593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3634066 ↔ P 32706593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 3634066 = iter 113 32706593 := by
  decide +kernel
/-- Cell 2 at j = 1577: u = 7 + 1577*8 = 12623, B = 7270930, arrivals 80/69. -/
theorem cell2_arrivals :
    iter 80 7270930 = 1 ∧ iter 69 65438369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7270930 ↔ P 65438369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7270930 ≠ iter k 65438369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1577: u = 11 + 1577*16 = 25243, B = 14540050, arrivals 219/219. -/
theorem cell3_arrivals :
    iter 219 14540050 = 1 ∧ iter 219 130860449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14540050 ↔ P 130860449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 23608118. -/
theorem cell3_meet : iter 31 14540050 = iter 31 130860449 := by
  decide +kernel
/-- Cell 4 at j = 1577: u = 19 + 1577*32 = 50483, B = 29078290, arrivals 98/117. -/
theorem cell4_arrivals :
    iter 98 29078290 = 1 ∧ iter 117 261704609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29078290 ↔ P 261704609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29078290 ≠ iter k 261704609 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1577: u = 3 + 1577*64 = 100931, B = 58136338, arrivals 110/194. -/
theorem cell5_arrivals :
    iter 110 58136338 = 1 ∧ iter 194 523227041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58136338 ↔ P 523227041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 193, value 2. -/
theorem cell5_meet : iter 193 58136338 = iter 193 523227041 := by
  decide +kernel
/-- Cell 6 at j = 1577: u = 99 + 1577*128 = 201955, B = 116326162, arrivals 119/119. -/
theorem cell6_arrivals :
    iter 119 116326162 = 1 ∧ iter 119 1046935457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116326162 ↔ P 1046935457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 6995342. -/
theorem cell6_meet : iter 31 116326162 = iter 31 1046935457 := by
  decide +kernel
/-- Cell 7 at j = 1577: u = 35 + 1577*256 = 403747, B = 232558354, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 232558354 = 1 ∧ iter 134 2093025185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232558354 ↔ P 2093025185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 34923143. -/
theorem cell7_meet : iter 17 232558354 = iter 17 2093025185 := by
  decide +kernel
/-- Cell 8 at j = 1577: u = 419 + 1577*512 = 807843, B = 465317650, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 465317650 = 1 ∧ iter 113 4187858849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465317650 ↔ P 4187858849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 26203673. -/
theorem cell8_meet : iter 20 465317650 = iter 20 4187858849 := by
  decide +kernel
/-- Cell 9 at j = 1577: u = 675 + 1577*1024 = 1615523, B = 930541330, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 930541330 = 1 ∧ iter 103 8374871969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930541330 ↔ P 8374871969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 26201027. -/
theorem cell9_meet : iter 21 930541330 = iter 21 8374871969 := by
  decide +kernel
/-- Cell 10 at j = 1577: u = 163 + 1577*2048 = 3229859, B = 1860398866, arrivals 137/137. -/
theorem cell10_arrivals :
    iter 137 1860398866 = 1 ∧ iter 137 16743589793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1860398866 ↔ P 16743589793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 34, value 4661507. -/
theorem cell10_meet : iter 34 1860398866 = iter 34 16743589793 := by
  decide +kernel
/-- Cell 11 at j = 1577: u = 1187 + 1577*4096 = 6460579, B = 3721293586, arrivals 154/154. -/
theorem cell11_arrivals :
    iter 154 3721293586 = 1 ∧ iter 154 33491642273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3721293586 ↔ P 33491642273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 149188088. -/
theorem cell11_meet : iter 30 3721293586 = iter 30 33491642273 := by
  decide +kernel
/-- Cell 12 at j = 1577: u = 7331 + 1577*8192 = 12926115, B = 7445442322, arrivals 117/163. -/
theorem cell12_arrivals :
    iter 117 7445442322 = 1 ∧ iter 163 67008980897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7445442322 ↔ P 67008980897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 7445442322 = iter 162 67008980897 := by
  decide +kernel
/-- Cell 13 at j = 1577: u = 3235 + 1577*16384 = 25840803, B = 14884302610, arrivals 221/202. -/
theorem cell13_arrivals :
    iter 221 14884302610 = 1 ∧ iter 202 133958723489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14884302610 ↔ P 133958723489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14884302610 ≠ iter k 133958723489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1577: u = 11427 + 1577*32768 = 51686563, B = 29771460370, arrivals 211/211. -/
theorem cell14_arrivals :
    iter 211 29771460370 = 1 ∧ iter 211 267943143329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29771460370 ↔ P 267943143329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 1050203. -/
theorem cell14_meet : iter 56 29771460370 = iter 56 267943143329 := by
  decide +kernel
/-- Cell 16 at j = 1577: u = 27811 + 1577*131072 = 206728355, B = 119075532562, arrivals 121/159. -/
theorem cell16_arrivals :
    iter 121 119075532562 = 1 ∧ iter 159 1071679793057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119075532562 ↔ P 1071679793057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 158, value 2. -/
theorem cell16_meet : iter 158 119075532562 = iter 158 1071679793057 := by
  decide +kernel
/-- Cell 17 at j = 1577: u = 224419 + 1577*262144 = 413625507, B = 238248292114, arrivals 122/130. -/
theorem cell17_arrivals :
    iter 122 238248292114 = 1 ∧ iter 130 2144234629025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238248292114 ↔ P 2144234629025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 129, value 2. -/
theorem cell17_meet : iter 129 238248292114 = iter 129 2144234629025 := by
  decide +kernel
/-- Cell 18 at j = 1577: u = 93347 + 1577*524288 = 826895523, B = 476291821330, arrivals 207/229. -/
theorem cell18_arrivals :
    iter 207 476291821330 = 1 ∧ iter 229 4286626391969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476291821330 ↔ P 4286626391969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 228, value 2. -/
theorem cell18_meet : iter 228 476291821330 = iter 228 4286626391969 := by
  decide +kernel
/-- Cell 28 at j = 1577: u = 409824419 + 1577*452984832 = 714766904483, B = 411705736982290, arrivals 150/150. -/
theorem cell28_arrivals :
    iter 150 411705736982290 = 1 ∧ iter 150 3705351632840609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411705736982290 ↔ P 3705351632840609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 128948755403. -/
theorem cell28_meet : iter 37 411705736982290 = iter 37 3705351632840609 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1577: [2, 4, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7270930 ≠ iter k 65438369 ∧
    iter k 29078290 ≠ iter k 261704609 ∧
    iter k 14884302610 ≠ iter k 133958723489 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1577

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2443.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2443, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2443 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2443.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2443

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










/-- Cell 0 at j = 2443: u = 0 + 2443*2 = 4886, B = 2814418, arrivals 112/88. -/
theorem cell0_arrivals :
    iter 112 2814418 = 1 ∧ iter 88 25329761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2814418 ↔ P 25329761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 2814418 = iter 111 25329761 := by
  decide +kernel
/-- Cell 1 at j = 2443: u = 1 + 2443*4 = 9773, B = 5629330, arrivals 94/105. -/
theorem cell1_arrivals :
    iter 94 5629330 = 1 ∧ iter 105 50663969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5629330 ↔ P 50663969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5629330 ≠ iter k 50663969 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2443: u = 7 + 2443*8 = 19551, B = 11261458, arrivals 90/106. -/
theorem cell2_arrivals :
    iter 90 11261458 = 1 ∧ iter 106 101353121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11261458 ↔ P 101353121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 105, value 2. -/
theorem cell2_meet : iter 105 11261458 = iter 105 101353121 := by
  decide +kernel
/-- Cell 3 at j = 2443: u = 11 + 2443*16 = 39099, B = 22521106, arrivals 123/123. -/
theorem cell3_arrivals :
    iter 123 22521106 = 1 ∧ iter 123 202689953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22521106 ↔ P 202689953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 38657. -/
theorem cell3_meet : iter 71 22521106 = iter 71 202689953 := by
  decide +kernel
/-- Cell 4 at j = 2443: u = 19 + 2443*32 = 78195, B = 45040402, arrivals 92/92. -/
theorem cell4_arrivals :
    iter 92 45040402 = 1 ∧ iter 92 405363617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45040402 ↔ P 405363617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 1910. -/
theorem cell4_meet : iter 70 45040402 = iter 70 405363617 := by
  decide +kernel
/-- Cell 5 at j = 2443: u = 3 + 2443*64 = 156355, B = 90060562, arrivals 109/109. -/
theorem cell5_arrivals :
    iter 109 90060562 = 1 ∧ iter 109 810545057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90060562 ↔ P 810545057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 4814084. -/
theorem cell5_meet : iter 28 90060562 = iter 28 810545057 := by
  decide +kernel
/-- Cell 6 at j = 2443: u = 99 + 2443*128 = 312803, B = 180174610, arrivals 94/194. -/
theorem cell6_arrivals :
    iter 94 180174610 = 1 ∧ iter 194 1621571489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180174610 ↔ P 1621571489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 193, value 2. -/
theorem cell6_meet : iter 193 180174610 = iter 193 1621571489 := by
  decide +kernel
/-- Cell 7 at j = 2443: u = 35 + 2443*256 = 625443, B = 360255250, arrivals 203/95. -/
theorem cell7_arrivals :
    iter 203 360255250 = 1 ∧ iter 95 3242297249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360255250 ↔ P 3242297249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 202, value 2. -/
theorem cell7_meet : iter 202 360255250 = iter 202 3242297249 := by
  decide +kernel
/-- Cell 8 at j = 2443: u = 419 + 2443*512 = 1251235, B = 720711442, arrivals 128/112. -/
theorem cell8_arrivals :
    iter 128 720711442 = 1 ∧ iter 112 6486402977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720711442 ↔ P 6486402977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 127, value 2. -/
theorem cell8_meet : iter 127 720711442 = iter 127 6486402977 := by
  decide +kernel
/-- Cell 9 at j = 2443: u = 675 + 2443*1024 = 2502307, B = 1441328914, arrivals 83/83. -/
theorem cell9_arrivals :
    iter 83 1441328914 = 1 ∧ iter 83 12971960225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1441328914 ↔ P 12971960225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 2285381. -/
theorem cell9_meet : iter 41 1441328914 = iter 41 12971960225 := by
  decide +kernel
/-- Cell 10 at j = 2443: u = 163 + 2443*2048 = 5003427, B = 2881974034, arrivals 160/206. -/
theorem cell10_arrivals :
    iter 160 2881974034 = 1 ∧ iter 206 25937766305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2881974034 ↔ P 25937766305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 2881974034 = iter 205 25937766305 := by
  decide +kernel
/-- Cell 11 at j = 2443: u = 1187 + 2443*4096 = 10007715, B = 5764443922, arrivals 188/207. -/
theorem cell11_arrivals :
    iter 188 5764443922 = 1 ∧ iter 207 51879995297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5764443922 ↔ P 51879995297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5764443922 ≠ iter k 51879995297 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2443: u = 7331 + 2443*8192 = 20020387, B = 11531742994, arrivals 197/189. -/
theorem cell12_arrivals :
    iter 197 11531742994 = 1 ∧ iter 189 103785686945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11531742994 ↔ P 103785686945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 11531742994 = iter 196 103785686945 := by
  decide +kernel
/-- Cell 13 at j = 2443: u = 3235 + 2443*16384 = 40029347, B = 23056903954, arrivals 87/190. -/
theorem cell13_arrivals :
    iter 87 23056903954 = 1 ∧ iter 190 207512135585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23056903954 ↔ P 207512135585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23056903954 ≠ iter k 207512135585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2443: u = 11427 + 2443*32768 = 80063651, B = 46116663058, arrivals 210/199. -/
theorem cell14_arrivals :
    iter 210 46116663058 = 1 ∧ iter 199 415049967521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46116663058 ↔ P 415049967521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46116663058 ≠ iter k 415049967521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2443: u = 27811 + 2443*131072 = 320236707, B = 184456343314, arrivals 104/90. -/
theorem cell16_arrivals :
    iter 104 184456343314 = 1 ∧ iter 90 1660107089825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184456343314 ↔ P 1660107089825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 103, value 2. -/
theorem cell16_meet : iter 103 184456343314 = iter 103 1660107089825 := by
  decide +kernel
/-- Cell 17 at j = 2443: u = 224419 + 2443*262144 = 640642211, B = 369009913618, arrivals 137/221. -/
theorem cell17_arrivals :
    iter 137 369009913618 = 1 ∧ iter 221 3321089222561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369009913618 ↔ P 3321089222561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 369009913618 = iter 220 3321089222561 := by
  decide +kernel
/-- Cell 18 at j = 2443: u = 93347 + 2443*524288 = 1280928931, B = 737815064338, arrivals 298/176. -/
theorem cell18_arrivals :
    iter 298 737815064338 = 1 ∧ iter 176 6640335579041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737815064338 ↔ P 6640335579041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 297, value 2. -/
theorem cell18_meet : iter 297 737815064338 = iter 297 6640335579041 := by
  decide +kernel
/-- Cell 28 at j = 2443: u = 409824419 + 2443*452984832 = 1107051768995, B = 637661818941202, arrivals 284/181. -/
theorem cell28_arrivals :
    iter 284 637661818941202 = 1 ∧ iter 181 5738956370470817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637661818941202 ↔ P 5738956370470817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 637661818941202 ≠ iter k 5738956370470817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2443: [1, 11, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5629330 ≠ iter k 50663969 ∧
    iter k 5764443922 ≠ iter k 51879995297 ∧
    iter k 23056903954 ≠ iter k 207512135585 ∧
    iter k 46116663058 ≠ iter k 415049967521 ∧
    iter k 637661818941202 ≠ iter k 5738956370470817 :=
  ⟨cell1_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2443

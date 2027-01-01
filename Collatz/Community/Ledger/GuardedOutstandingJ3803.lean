set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3803.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3803, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3803 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3803.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3803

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










/-- Cell 0 at j = 3803: u = 0 + 3803*2 = 7606, B = 4381138, arrivals 130/241. -/
theorem cell0_arrivals :
    iter 130 4381138 = 1 ∧ iter 241 39430241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4381138 ↔ P 39430241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4381138 ≠ iter k 39430241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3803: u = 1 + 3803*4 = 15213, B = 8762770, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 8762770 = 1 ∧ iter 120 78864929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8762770 ↔ P 78864929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 78068. -/
theorem cell1_meet : iter 29 8762770 = iter 29 78864929 := by
  decide +kernel
/-- Cell 2 at j = 3803: u = 7 + 3803*8 = 30431, B = 17528338, arrivals 270/270. -/
theorem cell2_arrivals :
    iter 270 17528338 = 1 ∧ iter 270 157755041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17528338 ↔ P 157755041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 40, value 4502486. -/
theorem cell2_meet : iter 40 17528338 = iter 40 157755041 := by
  decide +kernel
/-- Cell 3 at j = 3803: u = 11 + 3803*16 = 60859, B = 35054866, arrivals 133/103. -/
theorem cell3_arrivals :
    iter 133 35054866 = 1 ∧ iter 103 315493793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35054866 ↔ P 315493793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 35054866 = iter 132 315493793 := by
  decide +kernel
/-- Cell 4 at j = 3803: u = 19 + 3803*32 = 121715, B = 70107922, arrivals 115/134. -/
theorem cell4_arrivals :
    iter 115 70107922 = 1 ∧ iter 134 630971297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70107922 ↔ P 630971297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70107922 ≠ iter k 630971297 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3803: u = 3 + 3803*64 = 243395, B = 140195602, arrivals 246/181. -/
theorem cell5_arrivals :
    iter 246 140195602 = 1 ∧ iter 181 1261760417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140195602 ↔ P 1261760417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140195602 ≠ iter k 1261760417 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3803: u = 99 + 3803*128 = 486883, B = 280444690, arrivals 301/106. -/
theorem cell6_arrivals :
    iter 301 280444690 = 1 ∧ iter 106 2524002209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280444690 ↔ P 2524002209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 280444690 ≠ iter k 2524002209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3803: u = 35 + 3803*256 = 973603, B = 560795410, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 560795410 = 1 ∧ iter 121 5047158689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560795410 ↔ P 5047158689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 639502310. -/
theorem cell7_meet : iter 22 560795410 = iter 22 5047158689 := by
  decide +kernel
/-- Cell 8 at j = 3803: u = 419 + 3803*512 = 1947555, B = 1121791762, arrivals 111/122. -/
theorem cell8_arrivals :
    iter 111 1121791762 = 1 ∧ iter 122 10096125857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121791762 ↔ P 10096125857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1121791762 ≠ iter k 10096125857 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3803: u = 675 + 3803*1024 = 3894947, B = 2243489554, arrivals 128/123. -/
theorem cell9_arrivals :
    iter 128 2243489554 = 1 ∧ iter 123 20191405985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2243489554 ↔ P 20191405985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2243489554 ≠ iter k 20191405985 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3803: u = 163 + 3803*2048 = 7788707, B = 4486295314, arrivals 110/110. -/
theorem cell10_arrivals :
    iter 110 4486295314 = 1 ∧ iter 110 40376657825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4486295314 ↔ P 40376657825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 67, value 56333. -/
theorem cell10_meet : iter 67 4486295314 = iter 67 40376657825 := by
  decide +kernel
/-- Cell 11 at j = 3803: u = 1187 + 3803*4096 = 15578275, B = 8973086482, arrivals 252/141. -/
theorem cell11_arrivals :
    iter 252 8973086482 = 1 ∧ iter 141 80757778337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8973086482 ↔ P 80757778337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8973086482 ≠ iter k 80757778337 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3803: u = 7331 + 3803*8192 = 31161507, B = 17949028114, arrivals 180/126. -/
theorem cell12_arrivals :
    iter 180 17949028114 = 1 ∧ iter 126 161541253025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17949028114 ↔ P 161541253025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 17949028114 = iter 179 161541253025 := by
  decide +kernel
/-- Cell 13 at j = 3803: u = 3235 + 3803*16384 = 62311587, B = 35891474194, arrivals 189/127. -/
theorem cell13_arrivals :
    iter 189 35891474194 = 1 ∧ iter 127 323023267745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35891474194 ↔ P 323023267745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 35891474194 = iter 188 323023267745 := by
  decide +kernel
/-- Cell 14 at j = 3803: u = 11427 + 3803*32768 = 124628131, B = 71785803538, arrivals 217/217. -/
theorem cell14_arrivals :
    iter 217 71785803538 = 1 ∧ iter 217 646072231841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71785803538 ↔ P 646072231841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 94, value 2601848. -/
theorem cell14_meet : iter 94 71785803538 = iter 94 646072231841 := by
  decide +kernel
/-- Cell 16 at j = 3803: u = 27811 + 3803*131072 = 498494627, B = 287132905234, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 287132905234 = 1 ∧ iter 214 2584196147105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287132905234 ↔ P 2584196147105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 568457687. -/
theorem cell16_meet : iter 28 287132905234 = iter 28 2584196147105 := by
  decide +kernel
/-- Cell 17 at j = 3803: u = 224419 + 3803*262144 = 997158051, B = 574363037458, arrivals 120/215. -/
theorem cell17_arrivals :
    iter 120 574363037458 = 1 ∧ iter 215 5169267337121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574363037458 ↔ P 5169267337121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 574363037458 ≠ iter k 5169267337121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3803: u = 93347 + 3803*524288 = 1993960611, B = 1148521312018, arrivals 175/216. -/
theorem cell18_arrivals :
    iter 175 1148521312018 = 1 ∧ iter 216 10336691808161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1148521312018 ↔ P 10336691808161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1148521312018 ≠ iter k 10336691808161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3803: u = 409824419 + 3803*452984832 = 1723111140515, B = 992512016936722, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 992512016936722 = 1 ∧ iter 253 8932608152430497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992512016936722 ↔ P 8932608152430497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 123, value 16283. -/
theorem cell28_meet : iter 123 992512016936722 = iter 123 8932608152430497 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3803: [0, 4, 5, 6, 8, 9, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4381138 ≠ iter k 39430241 ∧
    iter k 70107922 ≠ iter k 630971297 ∧
    iter k 140195602 ≠ iter k 1261760417 ∧
    iter k 280444690 ≠ iter k 2524002209 ∧
    iter k 1121791762 ≠ iter k 10096125857 ∧
    iter k 2243489554 ≠ iter k 20191405985 ∧
    iter k 8973086482 ≠ iter k 80757778337 ∧
    iter k 574363037458 ≠ iter k 5169267337121 ∧
    iter k 1148521312018 ≠ iter k 10336691808161 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3803

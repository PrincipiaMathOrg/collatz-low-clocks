set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2992.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2992, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2992 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2992.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2992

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










/-- Cell 0 at j = 2992: u = 0 + 2992*2 = 5984, B = 3446866, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 3446866 = 1 ∧ iter 106 31021793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3446866 ↔ P 31021793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 69, value 2630. -/
theorem cell0_meet : iter 69 3446866 = iter 69 31021793 := by
  decide +kernel
/-- Cell 1 at j = 2992: u = 1 + 2992*4 = 11969, B = 6894226, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 6894226 = 1 ∧ iter 107 62048033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6894226 ↔ P 62048033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 15356. -/
theorem cell1_meet : iter 31 6894226 = iter 31 62048033 := by
  decide +kernel
/-- Cell 2 at j = 2992: u = 7 + 2992*8 = 23943, B = 13791250, arrivals 146/146. -/
theorem cell2_arrivals :
    iter 146 13791250 = 1 ∧ iter 146 124121249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13791250 ↔ P 124121249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 33, value 69113. -/
theorem cell2_meet : iter 33 13791250 = iter 33 124121249 := by
  decide +kernel
/-- Cell 3 at j = 2992: u = 11 + 2992*16 = 47883, B = 27580690, arrivals 231/128. -/
theorem cell3_arrivals :
    iter 231 27580690 = 1 ∧ iter 128 248226209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27580690 ↔ P 248226209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27580690 ≠ iter k 248226209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2992: u = 19 + 2992*32 = 95763, B = 55159570, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 55159570 = 1 ∧ iter 121 496436129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55159570 ↔ P 496436129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 327611. -/
theorem cell4_meet : iter 28 55159570 = iter 28 496436129 := by
  decide +kernel
/-- Cell 5 at j = 2992: u = 3 + 2992*64 = 191491, B = 110298898, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 110298898 = 1 ∧ iter 111 992690081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110298898 ↔ P 992690081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 84, value 209. -/
theorem cell5_meet : iter 84 110298898 = iter 84 992690081 := by
  decide +kernel
/-- Cell 6 at j = 2992: u = 99 + 2992*128 = 383075, B = 220651282, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 220651282 = 1 ∧ iter 112 1985861537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220651282 ↔ P 1985861537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 13978856. -/
theorem cell6_meet : iter 23 220651282 = iter 23 1985861537 := by
  decide +kernel
/-- Cell 7 at j = 2992: u = 35 + 2992*256 = 765987, B = 441208594, arrivals 197/197. -/
theorem cell7_arrivals :
    iter 197 441208594 = 1 ∧ iter 197 3970877345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441208594 ↔ P 3970877345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44170679. -/
theorem cell7_meet : iter 16 441208594 = iter 16 3970877345 := by
  decide +kernel
/-- Cell 8 at j = 2992: u = 419 + 2992*512 = 1532323, B = 882618130, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 882618130 = 1 ∧ iter 114 7943563169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882618130 ↔ P 7943563169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 66271106. -/
theorem cell8_meet : iter 18 882618130 = iter 18 7943563169 := by
  decide +kernel
/-- Cell 9 at j = 2992: u = 675 + 2992*1024 = 3064483, B = 1765142290, arrivals 218/80. -/
theorem cell9_arrivals :
    iter 218 1765142290 = 1 ∧ iter 80 15886280609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1765142290 ↔ P 15886280609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 217, value 2. -/
theorem cell9_meet : iter 217 1765142290 = iter 217 15886280609 := by
  decide +kernel
/-- Cell 10 at j = 2992: u = 163 + 2992*2048 = 6127779, B = 3529600786, arrivals 89/219. -/
theorem cell10_arrivals :
    iter 89 3529600786 = 1 ∧ iter 219 31766407073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3529600786 ↔ P 31766407073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 3529600786 = iter 218 31766407073 := by
  decide +kernel
/-- Cell 11 at j = 2992: u = 1187 + 2992*4096 = 12256419, B = 7059697426, arrivals 128/277. -/
theorem cell11_arrivals :
    iter 128 7059697426 = 1 ∧ iter 277 63537276833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7059697426 ↔ P 63537276833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7059697426 ≠ iter k 63537276833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2992: u = 7331 + 2992*8192 = 24517795, B = 14122250002, arrivals 148/240. -/
theorem cell12_arrivals :
    iter 148 14122250002 = 1 ∧ iter 240 127100250017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14122250002 ↔ P 127100250017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 239, value 2. -/
theorem cell12_meet : iter 239 14122250002 = iter 239 127100250017 := by
  decide +kernel
/-- Cell 13 at j = 2992: u = 3235 + 2992*16384 = 49024163, B = 28237917970, arrivals 203/195. -/
theorem cell13_arrivals :
    iter 203 28237917970 = 1 ∧ iter 195 254141261729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28237917970 ↔ P 254141261729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 28237917970 = iter 202 254141261729 := by
  decide +kernel
/-- Cell 14 at j = 2992: u = 11427 + 2992*32768 = 98053283, B = 56478691090, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 56478691090 = 1 ∧ iter 139 508308219809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56478691090 ↔ P 508308219809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 680042729. -/
theorem cell14_meet : iter 46 56478691090 = iter 46 508308219809 := by
  decide +kernel
/-- Cell 16 at j = 2992: u = 27811 + 2992*131072 = 392195235, B = 225904455442, arrivals 198/220. -/
theorem cell16_arrivals :
    iter 198 225904455442 = 1 ∧ iter 220 2033140098977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225904455442 ↔ P 2033140098977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 219, value 2. -/
theorem cell16_meet : iter 219 225904455442 = iter 219 2033140098977 := by
  decide +kernel
/-- Cell 17 at j = 2992: u = 224419 + 2992*262144 = 784559267, B = 451906137874, arrivals 226/142. -/
theorem cell17_arrivals :
    iter 226 451906137874 = 1 ∧ iter 142 4067155240865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451906137874 ↔ P 4067155240865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 225, value 2. -/
theorem cell17_meet : iter 225 451906137874 = iter 225 4067155240865 := by
  decide +kernel
/-- Cell 18 at j = 2992: u = 93347 + 2992*524288 = 1568763043, B = 903607512850, arrivals 124/173. -/
theorem cell18_arrivals :
    iter 124 903607512850 = 1 ∧ iter 173 8132467615649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903607512850 ↔ P 8132467615649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 903607512850 ≠ iter k 8132467615649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2992: u = 409824419 + 2992*452984832 = 1355740441763, B = 780906494455570, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 780906494455570 = 1 ∧ iter 175 7028158450100129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780906494455570 ↔ P 7028158450100129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 65296230428. -/
theorem cell28_meet : iter 50 780906494455570 = iter 50 7028158450100129 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2992: [3, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27580690 ≠ iter k 248226209 ∧
    iter k 7059697426 ≠ iter k 63537276833 ∧
    iter k 903607512850 ≠ iter k 8132467615649 :=
  ⟨cell3_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2992

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2807.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2807, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2807 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2807.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2807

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










/-- Cell 0 at j = 2807: u = 0 + 2807*2 = 5614, B = 3233746, arrivals 136/109. -/
theorem cell0_arrivals :
    iter 136 3233746 = 1 ∧ iter 109 29103713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3233746 ↔ P 29103713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3233746 ≠ iter k 29103713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2807: u = 1 + 2807*4 = 11229, B = 6467986, arrivals 72/156. -/
theorem cell1_arrivals :
    iter 72 6467986 = 1 ∧ iter 156 58211873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6467986 ↔ P 58211873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 6467986 = iter 155 58211873 := by
  decide +kernel
/-- Cell 2 at j = 2807: u = 7 + 2807*8 = 22463, B = 12938770, arrivals 133/119. -/
theorem cell2_arrivals :
    iter 133 12938770 = 1 ∧ iter 119 116448929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12938770 ↔ P 116448929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 12938770 = iter 132 116448929 := by
  decide +kernel
/-- Cell 3 at j = 2807: u = 11 + 2807*16 = 44923, B = 25875730, arrivals 158/82. -/
theorem cell3_arrivals :
    iter 158 25875730 = 1 ∧ iter 82 232881569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25875730 ↔ P 232881569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 25875730 = iter 157 232881569 := by
  decide +kernel
/-- Cell 4 at j = 2807: u = 19 + 2807*32 = 89843, B = 51749650, arrivals 140/140. -/
theorem cell4_arrivals :
    iter 140 51749650 = 1 ∧ iter 140 465746849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51749650 ↔ P 465746849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 389000. -/
theorem cell4_meet : iter 34 51749650 = iter 34 465746849 := by
  decide +kernel
/-- Cell 5 at j = 2807: u = 3 + 2807*64 = 179651, B = 103479058, arrivals 122/87. -/
theorem cell5_arrivals :
    iter 122 103479058 = 1 ∧ iter 87 931311521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103479058 ↔ P 931311521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103479058 ≠ iter k 931311521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2807: u = 99 + 2807*128 = 359395, B = 207011602, arrivals 169/123. -/
theorem cell6_arrivals :
    iter 169 207011602 = 1 ∧ iter 123 1863104417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207011602 ↔ P 1863104417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 207011602 = iter 168 1863104417 := by
  decide +kernel
/-- Cell 7 at j = 2807: u = 35 + 2807*256 = 718627, B = 413929234, arrivals 162/124. -/
theorem cell7_arrivals :
    iter 162 413929234 = 1 ∧ iter 124 3725363105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413929234 ↔ P 3725363105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 161, value 2. -/
theorem cell7_meet : iter 161 413929234 = iter 161 3725363105 := by
  decide +kernel
/-- Cell 8 at j = 2807: u = 419 + 2807*512 = 1437603, B = 828059410, arrivals 209/209. -/
theorem cell8_arrivals :
    iter 209 828059410 = 1 ∧ iter 209 7452534689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828059410 ↔ P 7452534689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 86, value 31619. -/
theorem cell8_meet : iter 86 828059410 = iter 86 7452534689 := by
  decide +kernel
/-- Cell 9 at j = 2807: u = 675 + 2807*1024 = 2875043, B = 1656024850, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1656024850 = 1 ∧ iter 126 14904223649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1656024850 ↔ P 14904223649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 26228414. -/
theorem cell9_meet : iter 25 1656024850 = iter 25 14904223649 := by
  decide +kernel
/-- Cell 10 at j = 2807: u = 163 + 2807*2048 = 5748899, B = 3311365906, arrivals 127/184. -/
theorem cell10_arrivals :
    iter 127 3311365906 = 1 ∧ iter 184 29802293153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3311365906 ↔ P 29802293153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3311365906 ≠ iter k 29802293153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2807: u = 1187 + 2807*4096 = 11498659, B = 6623227666, arrivals 204/204. -/
theorem cell11_arrivals :
    iter 204 6623227666 = 1 ∧ iter 204 59609048993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6623227666 ↔ P 59609048993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 35443676. -/
theorem cell11_meet : iter 44 6623227666 = iter 44 59609048993 := by
  decide +kernel
/-- Cell 12 at j = 2807: u = 7331 + 2807*8192 = 23002275, B = 13249310482, arrivals 205/289. -/
theorem cell12_arrivals :
    iter 205 13249310482 = 1 ∧ iter 289 119243794337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13249310482 ↔ P 119243794337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 288, value 2. -/
theorem cell12_meet : iter 288 13249310482 = iter 288 119243794337 := by
  decide +kernel
/-- Cell 13 at j = 2807: u = 3235 + 2807*16384 = 45993123, B = 26492038930, arrivals 130/130. -/
theorem cell13_arrivals :
    iter 130 26492038930 = 1 ∧ iter 130 238428350369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26492038930 ↔ P 238428350369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 80, value 266420. -/
theorem cell13_meet : iter 80 26492038930 = iter 80 238428350369 := by
  decide +kernel
/-- Cell 14 at j = 2807: u = 11427 + 2807*32768 = 91991203, B = 52986933010, arrivals 145/96. -/
theorem cell14_arrivals :
    iter 145 52986933010 = 1 ∧ iter 96 476882397089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52986933010 ↔ P 476882397089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52986933010 ≠ iter k 476882397089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2807: u = 27811 + 2807*131072 = 367946915, B = 211937423122, arrivals 163/147. -/
theorem cell16_arrivals :
    iter 163 211937423122 = 1 ∧ iter 147 1907436808097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211937423122 ↔ P 1907436808097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 162, value 2. -/
theorem cell16_meet : iter 162 211937423122 = iter 162 1907436808097 := by
  decide +kernel
/-- Cell 17 at j = 2807: u = 224419 + 2807*262144 = 736062627, B = 423972073234, arrivals 218/237. -/
theorem cell17_arrivals :
    iter 218 423972073234 = 1 ∧ iter 237 3815748659105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423972073234 ↔ P 3815748659105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 423972073234 ≠ iter k 3815748659105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2807: u = 93347 + 2807*524288 = 1471769763, B = 847739383570, arrivals 154/149. -/
theorem cell18_arrivals :
    iter 154 847739383570 = 1 ∧ iter 149 7629654452129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847739383570 ↔ P 7629654452129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 847739383570 ≠ iter k 7629654452129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2807: u = 409824419 + 2807*452984832 = 1271938247843, B = 732636430757650, arrivals 300/254. -/
theorem cell28_arrivals :
    iter 300 732636430757650 = 1 ∧ iter 254 6593727876818849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732636430757650 ↔ P 6593727876818849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 299, value 2. -/
theorem cell28_meet : iter 299 732636430757650 = iter 299 6593727876818849 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2807: [0, 5, 10, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3233746 ≠ iter k 29103713 ∧
    iter k 103479058 ≠ iter k 931311521 ∧
    iter k 3311365906 ≠ iter k 29802293153 ∧
    iter k 52986933010 ≠ iter k 476882397089 ∧
    iter k 423972073234 ≠ iter k 3815748659105 ∧
    iter k 847739383570 ≠ iter k 7629654452129 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2807

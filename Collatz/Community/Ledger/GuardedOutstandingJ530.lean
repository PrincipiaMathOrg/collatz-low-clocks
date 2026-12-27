set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 530.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 530, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 530 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 530.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ530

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










/-- Cell 0 at j = 530: u = 0 + 530*2 = 1060, B = 610642, arrivals 75/97. -/
theorem cell0_arrivals :
    iter 75 610642 = 1 ∧ iter 97 5495777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610642 ↔ P 5495777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 610642 = iter 96 5495777 := by
  decide +kernel
/-- Cell 1 at j = 530: u = 1 + 530*4 = 2121, B = 1221778, arrivals 76/152. -/
theorem cell1_arrivals :
    iter 76 1221778 = 1 ∧ iter 152 10996001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221778 ↔ P 10996001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 151, value 2. -/
theorem cell1_meet : iter 151 1221778 = iter 151 10996001 := by
  decide +kernel
/-- Cell 2 at j = 530: u = 7 + 530*8 = 4247, B = 2446354, arrivals 77/115. -/
theorem cell2_arrivals :
    iter 77 2446354 = 1 ∧ iter 115 22017185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2446354 ↔ P 22017185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 2446354 = iter 114 22017185 := by
  decide +kernel
/-- Cell 3 at j = 530: u = 11 + 530*16 = 8491, B = 4890898, arrivals 116/116. -/
theorem cell3_arrivals :
    iter 116 4890898 = 1 ∧ iter 116 44018081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4890898 ↔ P 44018081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 97, value 200. -/
theorem cell3_meet : iter 97 4890898 = iter 97 44018081 := by
  decide +kernel
/-- Cell 4 at j = 530: u = 19 + 530*32 = 16979, B = 9779986, arrivals 98/144. -/
theorem cell4_arrivals :
    iter 98 9779986 = 1 ∧ iter 144 88019873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9779986 ↔ P 88019873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 9779986 = iter 143 88019873 := by
  decide +kernel
/-- Cell 5 at j = 530: u = 3 + 530*64 = 33923, B = 19539730, arrivals 102/102. -/
theorem cell5_arrivals :
    iter 102 19539730 = 1 ∧ iter 102 175857569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19539730 ↔ P 175857569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 82, value 3980. -/
theorem cell5_meet : iter 82 19539730 = iter 82 175857569 := by
  decide +kernel
/-- Cell 6 at j = 530: u = 99 + 530*128 = 67939, B = 39132946, arrivals 138/138. -/
theorem cell6_arrivals :
    iter 138 39132946 = 1 ∧ iter 138 352196513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39132946 ↔ P 352196513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 14119697. -/
theorem cell6_meet : iter 30 39132946 = iter 30 352196513 := by
  decide +kernel
/-- Cell 7 at j = 530: u = 35 + 530*256 = 135715, B = 78171922, arrivals 120/150. -/
theorem cell7_arrivals :
    iter 120 78171922 = 1 ∧ iter 150 703547297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78171922 ↔ P 703547297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 149, value 2. -/
theorem cell7_meet : iter 149 78171922 = iter 149 703547297 := by
  decide +kernel
/-- Cell 8 at j = 530: u = 419 + 530*512 = 271779, B = 156544786, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 156544786 = 1 ∧ iter 167 1408903073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156544786 ↔ P 1408903073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 26446763. -/
theorem cell8_meet : iter 20 156544786 = iter 20 1408903073 := by
  decide +kernel
/-- Cell 9 at j = 530: u = 675 + 530*1024 = 543395, B = 312995602, arrivals 84/84. -/
theorem cell9_arrivals :
    iter 84 312995602 = 1 ∧ iter 84 2816960417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312995602 ↔ P 2816960417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 57, value 614. -/
theorem cell9_meet : iter 57 312995602 = iter 57 2816960417 := by
  decide +kernel
/-- Cell 10 at j = 530: u = 163 + 530*2048 = 1085603, B = 625307410, arrivals 123/123. -/
theorem cell10_arrivals :
    iter 123 625307410 = 1 ∧ iter 123 5627766689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625307410 ↔ P 5627766689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 49, value 313715. -/
theorem cell10_meet : iter 49 625307410 = iter 49 5627766689 := by
  decide +kernel
/-- Cell 11 at j = 530: u = 1187 + 530*4096 = 2172067, B = 1251110674, arrivals 246/208. -/
theorem cell11_arrivals :
    iter 246 1251110674 = 1 ∧ iter 208 11259996065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1251110674 ↔ P 11259996065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 245, value 2. -/
theorem cell11_meet : iter 245 1251110674 = iter 245 11259996065 := by
  decide +kernel
/-- Cell 12 at j = 530: u = 7331 + 530*8192 = 4349091, B = 2505076498, arrivals 201/201. -/
theorem cell12_arrivals :
    iter 201 2505076498 = 1 ∧ iter 201 22545688481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2505076498 ↔ P 22545688481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 126, value 8201. -/
theorem cell12_meet : iter 126 2505076498 = iter 126 22545688481 := by
  decide +kernel
/-- Cell 13 at j = 530: u = 3235 + 530*16384 = 8686755, B = 5003570962, arrivals 183/183. -/
theorem cell13_arrivals :
    iter 183 5003570962 = 1 ∧ iter 183 45032138657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5003570962 ↔ P 45032138657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 753932. -/
theorem cell13_meet : iter 65 5003570962 = iter 65 45032138657 := by
  decide +kernel
/-- Cell 14 at j = 530: u = 11427 + 530*32768 = 17378467, B = 10009997074, arrivals 249/127. -/
theorem cell14_arrivals :
    iter 249 10009997074 = 1 ∧ iter 127 90089973665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10009997074 ↔ P 90089973665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 248, value 2. -/
theorem cell14_meet : iter 248 10009997074 = iter 248 90089973665 := by
  decide +kernel
/-- Cell 16 at j = 530: u = 27811 + 530*131072 = 69495971, B = 40029679378, arrivals 186/91. -/
theorem cell16_arrivals :
    iter 186 40029679378 = 1 ∧ iter 91 360267114401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40029679378 ↔ P 360267114401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 40029679378 ≠ iter k 360267114401 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 530: u = 224419 + 530*262144 = 139160739, B = 80156585746, arrivals 149/130. -/
theorem cell17_arrivals :
    iter 149 80156585746 = 1 ∧ iter 130 721409271713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80156585746 ↔ P 721409271713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 80156585746 ≠ iter k 721409271713 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 530: u = 93347 + 530*524288 = 277965987, B = 160108408594, arrivals 234/234. -/
theorem cell18_arrivals :
    iter 234 160108408594 = 1 ∧ iter 234 1440975677345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160108408594 ↔ P 1440975677345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 57, value 25415552. -/
theorem cell18_meet : iter 57 160108408594 = iter 57 1440975677345 := by
  decide +kernel
/-- Cell 28 at j = 530: u = 409824419 + 530*452984832 = 240491785379, B = 138523268378386, arrivals 247/247. -/
theorem cell28_arrivals :
    iter 247 138523268378386 = 1 ∧ iter 247 1246709415405473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138523268378386 ↔ P 1246709415405473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 36607220210. -/
theorem cell28_meet : iter 42 138523268378386 = iter 42 1246709415405473 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 530: [16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 40029679378 ≠ iter k 360267114401 ∧
    iter k 80156585746 ≠ iter k 721409271713 :=
  ⟨cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ530

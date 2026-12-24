set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1321.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1321, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1321 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1321.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1321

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










/-- Cell 0 at j = 1321: u = 0 + 1321*2 = 2642, B = 1521874, arrivals 146/111. -/
theorem cell0_arrivals :
    iter 146 1521874 = 1 ∧ iter 111 13696865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1521874 ↔ P 13696865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1521874 ≠ iter k 13696865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1321: u = 1 + 1321*4 = 5285, B = 3044242, arrivals 109/158. -/
theorem cell1_arrivals :
    iter 109 3044242 = 1 ∧ iter 158 27398177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3044242 ↔ P 27398177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3044242 ≠ iter k 27398177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1321: u = 7 + 1321*8 = 10575, B = 6091282, arrivals 91/251. -/
theorem cell2_arrivals :
    iter 91 6091282 = 1 ∧ iter 251 54821537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6091282 ↔ P 54821537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 250, value 2. -/
theorem cell2_meet : iter 250 6091282 = iter 250 54821537 := by
  decide +kernel
/-- Cell 3 at j = 1321: u = 11 + 1321*16 = 21147, B = 12180754, arrivals 149/111. -/
theorem cell3_arrivals :
    iter 149 12180754 = 1 ∧ iter 111 109626785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12180754 ↔ P 109626785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 12180754 = iter 148 109626785 := by
  decide +kernel
/-- Cell 4 at j = 1321: u = 19 + 1321*32 = 42291, B = 24359698, arrivals 177/150. -/
theorem cell4_arrivals :
    iter 177 24359698 = 1 ∧ iter 150 219237281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24359698 ↔ P 219237281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24359698 ≠ iter k 219237281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1321: u = 3 + 1321*64 = 84547, B = 48699154, arrivals 113/151. -/
theorem cell5_arrivals :
    iter 113 48699154 = 1 ∧ iter 151 438292385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48699154 ↔ P 438292385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 48699154 = iter 150 438292385 := by
  decide +kernel
/-- Cell 6 at j = 1321: u = 99 + 1321*128 = 169187, B = 97451794, arrivals 190/152. -/
theorem cell6_arrivals :
    iter 190 97451794 = 1 ∧ iter 152 877066145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97451794 ↔ P 877066145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 97451794 = iter 189 877066145 := by
  decide +kernel
/-- Cell 7 at j = 1321: u = 35 + 1321*256 = 338211, B = 194809618, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 194809618 = 1 ∧ iter 134 1753286561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194809618 ↔ P 1753286561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 29254439. -/
theorem cell7_meet : iter 17 194809618 = iter 17 1753286561 := by
  decide +kernel
/-- Cell 8 at j = 1321: u = 419 + 1321*512 = 676771, B = 389820178, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 389820178 = 1 ∧ iter 97 3508381601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389820178 ↔ P 3508381601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 21952145. -/
theorem cell8_meet : iter 20 389820178 = iter 20 3508381601 := by
  decide +kernel
/-- Cell 9 at j = 1321: u = 675 + 1321*1024 = 1353379, B = 779546386, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 779546386 = 1 ∧ iter 101 7015917473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779546386 ↔ P 7015917473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 21949499. -/
theorem cell9_meet : iter 21 779546386 = iter 21 7015917473 := by
  decide +kernel
/-- Cell 10 at j = 1321: u = 163 + 1321*2048 = 2705571, B = 1558408978, arrivals 121/183. -/
theorem cell10_arrivals :
    iter 121 1558408978 = 1 ∧ iter 183 14025680801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1558408978 ↔ P 14025680801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 1558408978 = iter 182 14025680801 := by
  decide +kernel
/-- Cell 11 at j = 1321: u = 1187 + 1321*4096 = 5412003, B = 3117313810, arrivals 184/157. -/
theorem cell11_arrivals :
    iter 184 3117313810 = 1 ∧ iter 157 28055824289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3117313810 ↔ P 28055824289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3117313810 ≠ iter k 28055824289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1321: u = 7331 + 1321*8192 = 10828963, B = 6237482770, arrivals 158/196. -/
theorem cell12_arrivals :
    iter 158 6237482770 = 1 ∧ iter 196 56137344929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6237482770 ↔ P 56137344929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 6237482770 = iter 195 56137344929 := by
  decide +kernel
/-- Cell 13 at j = 1321: u = 3235 + 1321*16384 = 21646499, B = 12468383506, arrivals 140/102. -/
theorem cell13_arrivals :
    iter 140 12468383506 = 1 ∧ iter 102 112215451553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12468383506 ↔ P 112215451553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 139, value 2. -/
theorem cell13_meet : iter 139 12468383506 = iter 139 112215451553 := by
  decide +kernel
/-- Cell 14 at j = 1321: u = 11427 + 1321*32768 = 43297955, B = 24939622162, arrivals 141/171. -/
theorem cell14_arrivals :
    iter 141 24939622162 = 1 ∧ iter 171 224456599457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24939622162 ↔ P 224456599457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 24939622162 = iter 170 224456599457 := by
  decide +kernel
/-- Cell 16 at j = 1321: u = 27811 + 1321*131072 = 173173923, B = 99748179730, arrivals 162/127. -/
theorem cell16_arrivals :
    iter 162 99748179730 = 1 ∧ iter 127 897733617569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99748179730 ↔ P 897733617569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 99748179730 ≠ iter k 897733617569 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1321: u = 224419 + 1321*262144 = 346516643, B = 199593586450, arrivals 209/220. -/
theorem cell17_arrivals :
    iter 209 199593586450 = 1 ∧ iter 220 1796342278049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199593586450 ↔ P 1796342278049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 199593586450 ≠ iter k 1796342278049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1321: u = 93347 + 1321*524288 = 692677795, B = 398982410002, arrivals 145/183. -/
theorem cell18_arrivals :
    iter 145 398982410002 = 1 ∧ iter 183 3590841690017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398982410002 ↔ P 3590841690017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 398982410002 = iter 182 3590841690017 := by
  decide +kernel
/-- Cell 28 at j = 1321: u = 409824419 + 1321*452984832 = 598802787491, B = 344910405594898, arrivals 261/261. -/
theorem cell28_arrivals :
    iter 261 344910405594898 = 1 ∧ iter 261 3104193650354081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344910405594898 ↔ P 3104193650354081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 108028048997. -/
theorem cell28_meet : iter 37 344910405594898 = iter 37 3104193650354081 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1321: [0, 1, 4, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1521874 ≠ iter k 13696865 ∧
    iter k 3044242 ≠ iter k 27398177 ∧
    iter k 24359698 ≠ iter k 219237281 ∧
    iter k 3117313810 ≠ iter k 28055824289 ∧
    iter k 99748179730 ≠ iter k 897733617569 ∧
    iter k 199593586450 ≠ iter k 1796342278049 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1321

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2193.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2193, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2193 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2193.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2193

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










/-- Cell 0 at j = 2193: u = 0 + 2193*2 = 4386, B = 2526418, arrivals 161/153. -/
theorem cell0_arrivals :
    iter 161 2526418 = 1 ∧ iter 153 22737761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2526418 ↔ P 22737761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 160, value 2. -/
theorem cell0_meet : iter 160 2526418 = iter 160 22737761 := by
  decide +kernel
/-- Cell 1 at j = 2193: u = 1 + 2193*4 = 8773, B = 5053330, arrivals 73/162. -/
theorem cell1_arrivals :
    iter 73 5053330 = 1 ∧ iter 162 45479969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5053330 ↔ P 45479969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5053330 ≠ iter k 45479969 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2193: u = 7 + 2193*8 = 17551, B = 10109458, arrivals 79/155. -/
theorem cell2_arrivals :
    iter 79 10109458 = 1 ∧ iter 155 90985121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10109458 ↔ P 90985121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 10109458 = iter 154 90985121 := by
  decide +kernel
/-- Cell 3 at j = 2193: u = 11 + 2193*16 = 35099, B = 20217106, arrivals 175/107. -/
theorem cell3_arrivals :
    iter 175 20217106 = 1 ∧ iter 107 181953953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20217106 ↔ P 181953953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 174, value 2. -/
theorem cell3_meet : iter 174 20217106 = iter 174 181953953 := by
  decide +kernel
/-- Cell 4 at j = 2193: u = 19 + 2193*32 = 70195, B = 40432402, arrivals 92/160. -/
theorem cell4_arrivals :
    iter 92 40432402 = 1 ∧ iter 160 363891617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40432402 ↔ P 363891617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 40432402 = iter 159 363891617 := by
  decide +kernel
/-- Cell 5 at j = 2193: u = 3 + 2193*64 = 140355, B = 80844562, arrivals 166/93. -/
theorem cell5_arrivals :
    iter 166 80844562 = 1 ∧ iter 93 727601057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80844562 ↔ P 727601057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 80844562 ≠ iter k 727601057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2193: u = 99 + 2193*128 = 280803, B = 161742610, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 161742610 = 1 ∧ iter 102 1455683489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161742610 ↔ P 1455683489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 13662443. -/
theorem cell6_meet : iter 21 161742610 = iter 21 1455683489 := by
  decide +kernel
/-- Cell 7 at j = 2193: u = 35 + 2193*256 = 561443, B = 323391250, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 323391250 = 1 ∧ iter 95 2910521249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323391250 ↔ P 2910521249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 48563462. -/
theorem cell7_meet : iter 17 323391250 = iter 17 2910521249 := by
  decide +kernel
/-- Cell 8 at j = 2193: u = 419 + 2193*512 = 1123235, B = 646983442, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 646983442 = 1 ∧ iter 123 5822850977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646983442 ↔ P 5822850977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 63, value 1169840. -/
theorem cell8_meet : iter 63 646983442 = iter 63 5822850977 := by
  decide +kernel
/-- Cell 9 at j = 2193: u = 675 + 2193*1024 = 2246307, B = 1293872914, arrivals 181/113. -/
theorem cell9_arrivals :
    iter 181 1293872914 = 1 ∧ iter 113 11644856225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1293872914 ↔ P 11644856225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 180, value 2. -/
theorem cell9_meet : iter 180 1293872914 = iter 180 11644856225 := by
  decide +kernel
/-- Cell 10 at j = 2193: u = 163 + 2193*2048 = 4491427, B = 2587062034, arrivals 98/171. -/
theorem cell10_arrivals :
    iter 98 2587062034 = 1 ∧ iter 171 23283558305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2587062034 ↔ P 23283558305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2587062034 ≠ iter k 23283558305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2193: u = 1187 + 2193*4096 = 8983715, B = 5174619922, arrivals 229/172. -/
theorem cell11_arrivals :
    iter 229 5174619922 = 1 ∧ iter 172 46571579297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5174619922 ↔ P 46571579297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5174619922 ≠ iter k 46571579297 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2193: u = 7331 + 2193*8192 = 17972387, B = 10352094994, arrivals 165/157. -/
theorem cell12_arrivals :
    iter 165 10352094994 = 1 ∧ iter 157 93168854945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10352094994 ↔ P 93168854945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 10352094994 = iter 164 93168854945 := by
  decide +kernel
/-- Cell 13 at j = 2193: u = 3235 + 2193*16384 = 35933347, B = 20697607954, arrivals 185/185. -/
theorem cell13_arrivals :
    iter 185 20697607954 = 1 ∧ iter 185 186278471585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20697607954 ↔ P 186278471585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 157705481. -/
theorem cell13_meet : iter 53 20697607954 = iter 53 186278471585 := by
  decide +kernel
/-- Cell 14 at j = 2193: u = 11427 + 2193*32768 = 71871651, B = 41398071058, arrivals 118/102. -/
theorem cell14_arrivals :
    iter 118 41398071058 = 1 ∧ iter 102 372582639521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41398071058 ↔ P 372582639521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 117, value 2. -/
theorem cell14_meet : iter 117 41398071058 = iter 117 372582639521 := by
  decide +kernel
/-- Cell 16 at j = 2193: u = 27811 + 2193*131072 = 287468707, B = 165581975314, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 165581975314 = 1 ∧ iter 169 1490237777825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165581975314 ↔ P 1490237777825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 77, value 493391. -/
theorem cell16_meet : iter 77 165581975314 = iter 77 1490237777825 := by
  decide +kernel
/-- Cell 17 at j = 2193: u = 224419 + 2193*262144 = 575106211, B = 331261177618, arrivals 94/132. -/
theorem cell17_arrivals :
    iter 94 331261177618 = 1 ∧ iter 132 2981350598561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331261177618 ↔ P 2981350598561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 131, value 2. -/
theorem cell17_meet : iter 131 331261177618 = iter 131 2981350598561 := by
  decide +kernel
/-- Cell 18 at j = 2193: u = 93347 + 2193*524288 = 1149856931, B = 662317592338, arrivals 190/190. -/
theorem cell18_arrivals :
    iter 190 662317592338 = 1 ∧ iter 190 5960858331041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662317592338 ↔ P 5960858331041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 133, value 1883. -/
theorem cell18_meet : iter 133 662317592338 = iter 133 5960858331041 := by
  decide +kernel
/-- Cell 28 at j = 2193: u = 409824419 + 2193*452984832 = 993805560995, B = 572432003133202, arrivals 168/333. -/
theorem cell28_arrivals :
    iter 168 572432003133202 = 1 ∧ iter 333 5151888028198817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572432003133202 ↔ P 5151888028198817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 572432003133202 ≠ iter k 5151888028198817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2193: [1, 5, 10, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5053330 ≠ iter k 45479969 ∧
    iter k 80844562 ≠ iter k 727601057 ∧
    iter k 2587062034 ≠ iter k 23283558305 ∧
    iter k 5174619922 ≠ iter k 46571579297 ∧
    iter k 572432003133202 ≠ iter k 5151888028198817 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2193

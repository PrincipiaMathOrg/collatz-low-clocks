set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4116.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4116, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4116 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4116.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4116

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










/-- Cell 0 at j = 4116: u = 0 + 4116*2 = 8232, B = 4741714, arrivals 84/100. -/
theorem cell0_arrivals :
    iter 84 4741714 = 1 ∧ iter 100 42675425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4741714 ↔ P 42675425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 4741714 = iter 99 42675425 := by
  decide +kernel
/-- Cell 1 at j = 4116: u = 1 + 4116*4 = 16465, B = 9483922, arrivals 101/147. -/
theorem cell1_arrivals :
    iter 101 9483922 = 1 ∧ iter 147 85355297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9483922 ↔ P 85355297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 9483922 = iter 146 85355297 := by
  decide +kernel
/-- Cell 2 at j = 4116: u = 7 + 4116*8 = 32935, B = 18970642, arrivals 137/102. -/
theorem cell2_arrivals :
    iter 137 18970642 = 1 ∧ iter 102 170735777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18970642 ↔ P 170735777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18970642 ≠ iter k 170735777 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4116: u = 11 + 4116*16 = 65867, B = 37939474, arrivals 92/87. -/
theorem cell3_arrivals :
    iter 92 37939474 = 1 ∧ iter 87 341455265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37939474 ↔ P 341455265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37939474 ≠ iter k 341455265 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4116: u = 19 + 4116*32 = 131731, B = 75877138, arrivals 215/88. -/
theorem cell4_arrivals :
    iter 215 75877138 = 1 ∧ iter 88 682894241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75877138 ↔ P 682894241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75877138 ≠ iter k 682894241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4116: u = 3 + 4116*64 = 263427, B = 151734034, arrivals 189/105. -/
theorem cell5_arrivals :
    iter 189 151734034 = 1 ∧ iter 105 1365606305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151734034 ↔ P 1365606305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 151734034 = iter 188 1365606305 := by
  decide +kernel
/-- Cell 6 at j = 4116: u = 99 + 4116*128 = 526947, B = 303521554, arrivals 125/174. -/
theorem cell6_arrivals :
    iter 125 303521554 = 1 ∧ iter 174 2731693985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303521554 ↔ P 2731693985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 303521554 ≠ iter k 2731693985 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4116: u = 35 + 4116*256 = 1053731, B = 606949138, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 606949138 = 1 ∧ iter 96 5462542241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606949138 ↔ P 5462542241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60763448. -/
theorem cell7_meet : iter 16 606949138 = iter 16 5462542241 := by
  decide +kernel
/-- Cell 8 at j = 4116: u = 419 + 4116*512 = 2107811, B = 1214099218, arrivals 146/219. -/
theorem cell8_arrivals :
    iter 146 1214099218 = 1 ∧ iter 219 10926892961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214099218 ↔ P 10926892961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1214099218 ≠ iter k 10926892961 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4116: u = 675 + 4116*1024 = 4215459, B = 2428104466, arrivals 220/220. -/
theorem cell9_arrivals :
    iter 220 2428104466 = 1 ∧ iter 220 21852940193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2428104466 ↔ P 21852940193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 143, value 398. -/
theorem cell9_meet : iter 143 2428104466 = iter 143 21852940193 := by
  decide +kernel
/-- Cell 10 at j = 4116: u = 163 + 4116*2048 = 8429731, B = 4855525138, arrivals 99/164. -/
theorem cell10_arrivals :
    iter 99 4855525138 = 1 ∧ iter 164 43699726241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4855525138 ↔ P 43699726241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4855525138 ≠ iter k 43699726241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4116: u = 1187 + 4116*4096 = 16860323, B = 9711546130, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 9711546130 = 1 ∧ iter 157 87403915169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9711546130 ↔ P 87403915169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 320807. -/
theorem cell11_meet : iter 45 9711546130 = iter 45 87403915169 := by
  decide +kernel
/-- Cell 12 at j = 4116: u = 7331 + 4116*8192 = 33725603, B = 19425947410, arrivals 112/204. -/
theorem cell12_arrivals :
    iter 112 19425947410 = 1 ∧ iter 204 174833526689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19425947410 ↔ P 174833526689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 19425947410 = iter 203 174833526689 := by
  decide +kernel
/-- Cell 13 at j = 4116: u = 3235 + 4116*16384 = 67439779, B = 38845312786, arrivals 186/178. -/
theorem cell13_arrivals :
    iter 186 38845312786 = 1 ∧ iter 178 349607815073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38845312786 ↔ P 349607815073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 38845312786 = iter 185 349607815073 := by
  decide +kernel
/-- Cell 14 at j = 4116: u = 11427 + 4116*32768 = 134884515, B = 77693480722, arrivals 271/187. -/
theorem cell14_arrivals :
    iter 271 77693480722 = 1 ∧ iter 187 699241326497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77693480722 ↔ P 699241326497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 270, value 2. -/
theorem cell14_meet : iter 270 77693480722 = iter 270 699241326497 := by
  decide +kernel
/-- Cell 16 at j = 4116: u = 27811 + 4116*131072 = 539520163, B = 310763613970, arrivals 105/151. -/
theorem cell16_arrivals :
    iter 105 310763613970 = 1 ∧ iter 151 2796872525729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310763613970 ↔ P 2796872525729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 2. -/
theorem cell16_meet : iter 150 310763613970 = iter 150 2796872525729 := by
  decide +kernel
/-- Cell 17 at j = 4116: u = 224419 + 4116*262144 = 1079209123, B = 621624454930, arrivals 136/228. -/
theorem cell17_arrivals :
    iter 136 621624454930 = 1 ∧ iter 228 5594620094369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621624454930 ↔ P 5594620094369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 621624454930 = iter 227 5594620094369 := by
  decide +kernel
/-- Cell 18 at j = 4116: u = 93347 + 4116*524288 = 2158062755, B = 1243044146962, arrivals 137/183. -/
theorem cell18_arrivals :
    iter 137 1243044146962 = 1 ∧ iter 183 11187397322657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1243044146962 ↔ P 11187397322657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1243044146962 = iter 182 11187397322657 := by
  decide +kernel
/-- Cell 28 at j = 4116: u = 409824419 + 4116*452984832 = 1864895392931, B = 1074179746328338, arrivals 191/161. -/
theorem cell28_arrivals :
    iter 191 1074179746328338 = 1 ∧ iter 161 9667617716955041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074179746328338 ↔ P 9667617716955041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 1074179746328338 = iter 190 9667617716955041 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4116: [2, 3, 4, 6, 8, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18970642 ≠ iter k 170735777 ∧
    iter k 37939474 ≠ iter k 341455265 ∧
    iter k 75877138 ≠ iter k 682894241 ∧
    iter k 303521554 ≠ iter k 2731693985 ∧
    iter k 1214099218 ≠ iter k 10926892961 ∧
    iter k 4855525138 ≠ iter k 43699726241 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ4116

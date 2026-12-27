set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2576.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2576, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2576 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2576.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2576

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










/-- Cell 0 at j = 2576: u = 0 + 2576*2 = 5152, B = 2967634, arrivals 66/166. -/
theorem cell0_arrivals :
    iter 66 2967634 = 1 ∧ iter 166 26708705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2967634 ↔ P 26708705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 165, value 2. -/
theorem cell0_meet : iter 165 2967634 = iter 165 26708705 := by
  decide +kernel
/-- Cell 1 at j = 2576: u = 1 + 2576*4 = 10305, B = 5935762, arrivals 151/67. -/
theorem cell1_arrivals :
    iter 151 5935762 = 1 ∧ iter 67 53421857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5935762 ↔ P 53421857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 150, value 2. -/
theorem cell1_meet : iter 150 5935762 = iter 150 53421857 := by
  decide +kernel
/-- Cell 2 at j = 2576: u = 7 + 2576*8 = 20615, B = 11874322, arrivals 130/130. -/
theorem cell2_arrivals :
    iter 130 11874322 = 1 ∧ iter 130 106868897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11874322 ↔ P 106868897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 173. -/
theorem cell2_meet : iter 108 11874322 = iter 108 106868897 := by
  decide +kernel
/-- Cell 3 at j = 2576: u = 11 + 2576*16 = 41227, B = 23746834, arrivals 115/99. -/
theorem cell3_arrivals :
    iter 115 23746834 = 1 ∧ iter 99 213721505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23746834 ↔ P 213721505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 23746834 = iter 114 213721505 := by
  decide +kernel
/-- Cell 4 at j = 2576: u = 19 + 2576*32 = 82451, B = 47491858, arrivals 116/70. -/
theorem cell4_arrivals :
    iter 116 47491858 = 1 ∧ iter 70 427426721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47491858 ↔ P 427426721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 47491858 = iter 115 427426721 := by
  decide +kernel
/-- Cell 5 at j = 2576: u = 3 + 2576*64 = 164867, B = 94963474, arrivals 101/144. -/
theorem cell5_arrivals :
    iter 101 94963474 = 1 ∧ iter 144 854671265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94963474 ↔ P 854671265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 94963474 ≠ iter k 854671265 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2576: u = 99 + 2576*128 = 329827, B = 189980434, arrivals 126/134. -/
theorem cell6_arrivals :
    iter 126 189980434 = 1 ∧ iter 134 1709823905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189980434 ↔ P 1709823905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 189980434 = iter 133 1709823905 := by
  decide +kernel
/-- Cell 7 at j = 2576: u = 35 + 2576*256 = 659491, B = 379866898, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 379866898 = 1 ∧ iter 89 3418802081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379866898 ↔ P 3418802081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38029583. -/
theorem cell7_meet : iter 16 379866898 = iter 16 3418802081 := by
  decide +kernel
/-- Cell 8 at j = 2576: u = 419 + 2576*512 = 1319331, B = 759934738, arrivals 193/193. -/
theorem cell8_arrivals :
    iter 193 759934738 = 1 ∧ iter 193 6839412641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759934738 ↔ P 6839412641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 57059462. -/
theorem cell8_meet : iter 18 759934738 = iter 18 6839412641 := by
  decide +kernel
/-- Cell 9 at j = 2576: u = 675 + 2576*1024 = 2638499, B = 1519775506, arrivals 137/148. -/
theorem cell9_arrivals :
    iter 137 1519775506 = 1 ∧ iter 148 13677979553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1519775506 ↔ P 13677979553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1519775506 ≠ iter k 13677979553 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2576: u = 163 + 2576*2048 = 5275811, B = 3038867218, arrivals 149/214. -/
theorem cell10_arrivals :
    iter 149 3038867218 = 1 ∧ iter 214 27349804961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3038867218 ↔ P 27349804961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3038867218 ≠ iter k 27349804961 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2576: u = 1187 + 2576*4096 = 10552483, B = 6078230290, arrivals 161/123. -/
theorem cell11_arrivals :
    iter 161 6078230290 = 1 ∧ iter 123 54704072609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6078230290 ↔ P 54704072609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 6078230290 = iter 160 54704072609 := by
  decide +kernel
/-- Cell 12 at j = 2576: u = 7331 + 2576*8192 = 21109923, B = 12159315730, arrivals 197/197. -/
theorem cell12_arrivals :
    iter 197 12159315730 = 1 ∧ iter 197 109433841569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12159315730 ↔ P 109433841569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 102, value 139445. -/
theorem cell12_meet : iter 102 12159315730 = iter 102 109433841569 := by
  decide +kernel
/-- Cell 13 at j = 2576: u = 3235 + 2576*16384 = 42208419, B = 24312049426, arrivals 141/141. -/
theorem cell13_arrivals :
    iter 141 24312049426 = 1 ∧ iter 141 218808444833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24312049426 ↔ P 218808444833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 205596431. -/
theorem cell13_meet : iter 37 24312049426 = iter 37 218808444833 := by
  decide +kernel
/-- Cell 14 at j = 2576: u = 11427 + 2576*32768 = 84421795, B = 48626954002, arrivals 142/142. -/
theorem cell14_arrivals :
    iter 142 48626954002 = 1 ∧ iter 142 437642586017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48626954002 ↔ P 437642586017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 120, value 173. -/
theorem cell14_meet : iter 120 48626954002 = iter 120 437642586017 := by
  decide +kernel
/-- Cell 16 at j = 2576: u = 27811 + 2576*131072 = 337669283, B = 194497507090, arrivals 209/201. -/
theorem cell16_arrivals :
    iter 209 194497507090 = 1 ∧ iter 201 1750477563809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194497507090 ↔ P 1750477563809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 194497507090 = iter 208 1750477563809 := by
  decide +kernel
/-- Cell 17 at j = 2576: u = 224419 + 2576*262144 = 675507363, B = 389092241170, arrivals 129/137. -/
theorem cell17_arrivals :
    iter 129 389092241170 = 1 ∧ iter 137 3501830170529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389092241170 ↔ P 3501830170529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 136, value 2. -/
theorem cell17_meet : iter 136 389092241170 = iter 136 3501830170529 := by
  decide +kernel
/-- Cell 18 at j = 2576: u = 93347 + 2576*524288 = 1350659235, B = 777979719442, arrivals 203/114. -/
theorem cell18_arrivals :
    iter 203 777979719442 = 1 ∧ iter 114 7001817474977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777979719442 ↔ P 7001817474977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 777979719442 ≠ iter k 7001817474977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2576: u = 409824419 + 2576*452984832 = 1167298751651, B = 672364080951058, arrivals 189/189. -/
theorem cell28_arrivals :
    iter 189 672364080951058 = 1 ∧ iter 189 6051276728559521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672364080951058 ↔ P 6051276728559521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 355368166805. -/
theorem cell28_meet : iter 41 672364080951058 = iter 41 6051276728559521 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2576: [5, 9, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 94963474 ≠ iter k 854671265 ∧
    iter k 1519775506 ≠ iter k 13677979553 ∧
    iter k 3038867218 ≠ iter k 27349804961 ∧
    iter k 777979719442 ≠ iter k 7001817474977 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2576

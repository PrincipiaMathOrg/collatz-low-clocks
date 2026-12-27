set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2684.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2684, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2684 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2684.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2684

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










/-- Cell 0 at j = 2684: u = 0 + 2684*2 = 5368, B = 3092050, arrivals 109/109. -/
theorem cell0_arrivals :
    iter 109 3092050 = 1 ∧ iter 109 27828449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3092050 ↔ P 27828449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 70, value 1181. -/
theorem cell0_meet : iter 70 3092050 = iter 70 27828449 := by
  decide +kernel
/-- Cell 1 at j = 2684: u = 1 + 2684*4 = 10737, B = 6184594, arrivals 140/110. -/
theorem cell1_arrivals :
    iter 140 6184594 = 1 ∧ iter 110 55661345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6184594 ↔ P 55661345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 6184594 = iter 139 55661345 := by
  decide +kernel
/-- Cell 2 at j = 2684: u = 7 + 2684*8 = 21479, B = 12371986, arrivals 111/233. -/
theorem cell2_arrivals :
    iter 111 12371986 = 1 ∧ iter 233 111347873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12371986 ↔ P 111347873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 232, value 2. -/
theorem cell2_meet : iter 232 12371986 = iter 232 111347873 := by
  decide +kernel
/-- Cell 3 at j = 2684: u = 11 + 2684*16 = 42955, B = 24742162, arrivals 196/234. -/
theorem cell3_arrivals :
    iter 196 24742162 = 1 ∧ iter 234 222679457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24742162 ↔ P 222679457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 233, value 2. -/
theorem cell3_meet : iter 233 24742162 = iter 233 222679457 := by
  decide +kernel
/-- Cell 4 at j = 2684: u = 19 + 2684*32 = 85907, B = 49482514, arrivals 124/113. -/
theorem cell4_arrivals :
    iter 124 49482514 = 1 ∧ iter 113 445342625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49482514 ↔ P 445342625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49482514 ≠ iter k 445342625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2684: u = 3 + 2684*64 = 171779, B = 98944786, arrivals 179/76. -/
theorem cell5_arrivals :
    iter 179 98944786 = 1 ∧ iter 76 890503073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98944786 ↔ P 890503073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 98944786 ≠ iter k 890503073 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2684: u = 99 + 2684*128 = 343651, B = 197943058, arrivals 129/145. -/
theorem cell6_arrivals :
    iter 129 197943058 = 1 ∧ iter 145 1781487521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197943058 ↔ P 1781487521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 197943058 = iter 144 1781487521 := by
  decide +kernel
/-- Cell 7 at j = 2684: u = 35 + 2684*256 = 687139, B = 395792146, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 395792146 = 1 ∧ iter 173 3562129313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395792146 ↔ P 3562129313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39623906. -/
theorem cell7_meet : iter 16 395792146 = iter 16 3562129313 := by
  decide +kernel
/-- Cell 8 at j = 2684: u = 419 + 2684*512 = 1374627, B = 791785234, arrivals 131/155. -/
theorem cell8_arrivals :
    iter 131 791785234 = 1 ∧ iter 155 7126067105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791785234 ↔ P 7126067105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 154, value 2. -/
theorem cell8_meet : iter 154 791785234 = iter 154 7126067105 := by
  decide +kernel
/-- Cell 9 at j = 2684: u = 675 + 2684*1024 = 2749091, B = 1583476498, arrivals 80/167. -/
theorem cell9_arrivals :
    iter 80 1583476498 = 1 ∧ iter 167 14251288481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1583476498 ↔ P 14251288481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1583476498 ≠ iter k 14251288481 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2684: u = 163 + 2684*2048 = 5496995, B = 3166269202, arrivals 119/268. -/
theorem cell10_arrivals :
    iter 119 3166269202 = 1 ∧ iter 268 28496422817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3166269202 ↔ P 28496422817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3166269202 ≠ iter k 28496422817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2684: u = 1187 + 2684*4096 = 10994851, B = 6333034258, arrivals 147/120. -/
theorem cell11_arrivals :
    iter 147 6333034258 = 1 ∧ iter 120 56997308321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6333034258 ↔ P 56997308321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6333034258 ≠ iter k 56997308321 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2684: u = 7331 + 2684*8192 = 21994659, B = 12668923666, arrivals 243/243. -/
theorem cell12_arrivals :
    iter 243 12668923666 = 1 ∧ iter 243 114020312993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12668923666 ↔ P 114020312993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 82, value 31853. -/
theorem cell12_meet : iter 82 12668923666 = iter 82 114020312993 := by
  decide +kernel
/-- Cell 13 at j = 2684: u = 3235 + 2684*16384 = 43977891, B = 25331265298, arrivals 225/225. -/
theorem cell13_arrivals :
    iter 225 25331265298 = 1 ∧ iter 225 227981387681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25331265298 ↔ P 227981387681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 14297159. -/
theorem cell13_meet : iter 52 25331265298 = iter 52 227981387681 := by
  decide +kernel
/-- Cell 14 at j = 2684: u = 11427 + 2684*32768 = 87960739, B = 50665385746, arrivals 207/207. -/
theorem cell14_arrivals :
    iter 207 50665385746 = 1 ∧ iter 207 455988471713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50665385746 ↔ P 455988471713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 147, value 41978. -/
theorem cell14_meet : iter 147 50665385746 = iter 147 455988471713 := by
  decide +kernel
/-- Cell 16 at j = 2684: u = 27811 + 2684*131072 = 351825059, B = 202651234066, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 202651234066 = 1 ∧ iter 182 1823861106593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202651234066 ↔ P 1823861106593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 1015545701. -/
theorem cell16_meet : iter 33 202651234066 = iter 33 1823861106593 := by
  decide +kernel
/-- Cell 17 at j = 2684: u = 224419 + 2684*262144 = 703818915, B = 405399695122, arrivals 145/183. -/
theorem cell17_arrivals :
    iter 145 405399695122 = 1 ∧ iter 183 3648597256097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405399695122 ↔ P 3648597256097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 405399695122 = iter 182 3648597256097 := by
  decide +kernel
/-- Cell 18 at j = 2684: u = 93347 + 2684*524288 = 1407282339, B = 810594627346, arrivals 230/230. -/
theorem cell18_arrivals :
    iter 230 810594627346 = 1 ∧ iter 230 7295351646113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810594627346 ↔ P 7295351646113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 20. -/
theorem cell18_meet : iter 224 810594627346 = iter 224 7295351646113 := by
  decide +kernel
/-- Cell 28 at j = 2684: u = 409824419 + 2684*452984832 = 1216221113507, B = 700543361380114, arrivals 216/235. -/
theorem cell28_arrivals :
    iter 216 700543361380114 = 1 ∧ iter 235 6304890252421025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700543361380114 ↔ P 6304890252421025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 700543361380114 ≠ iter k 6304890252421025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2684: [4, 5, 9, 10, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 49482514 ≠ iter k 445342625 ∧
    iter k 98944786 ≠ iter k 890503073 ∧
    iter k 1583476498 ≠ iter k 14251288481 ∧
    iter k 3166269202 ≠ iter k 28496422817 ∧
    iter k 6333034258 ≠ iter k 56997308321 ∧
    iter k 700543361380114 ≠ iter k 6304890252421025 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2684

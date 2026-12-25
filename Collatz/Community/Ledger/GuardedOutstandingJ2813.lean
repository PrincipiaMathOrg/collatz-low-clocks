set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2813.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2813, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2813 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2813.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2813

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










/-- Cell 0 at j = 2813: u = 0 + 2813*2 = 5626, B = 3240658, arrivals 109/155. -/
theorem cell0_arrivals :
    iter 109 3240658 = 1 ∧ iter 155 29165921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3240658 ↔ P 29165921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3240658 = iter 154 29165921 := by
  decide +kernel
/-- Cell 1 at j = 2813: u = 1 + 2813*4 = 11253, B = 6481810, arrivals 64/91. -/
theorem cell1_arrivals :
    iter 64 6481810 = 1 ∧ iter 91 58336289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6481810 ↔ P 58336289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6481810 ≠ iter k 58336289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2813: u = 7 + 2813*8 = 22511, B = 12966418, arrivals 138/65. -/
theorem cell2_arrivals :
    iter 138 12966418 = 1 ∧ iter 65 116697761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12966418 ↔ P 116697761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12966418 ≠ iter k 116697761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2813: u = 11 + 2813*16 = 45019, B = 25931026, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 25931026 = 1 ∧ iter 150 233379233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25931026 ↔ P 233379233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 911. -/
theorem cell3_meet : iter 121 25931026 = iter 121 233379233 := by
  decide +kernel
/-- Cell 4 at j = 2813: u = 19 + 2813*32 = 90035, B = 51860242, arrivals 132/140. -/
theorem cell4_arrivals :
    iter 132 51860242 = 1 ∧ iter 140 466742177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51860242 ↔ P 466742177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 51860242 = iter 139 466742177 := by
  decide +kernel
/-- Cell 5 at j = 2813: u = 3 + 2813*64 = 180035, B = 103700242, arrivals 225/95. -/
theorem cell5_arrivals :
    iter 225 103700242 = 1 ∧ iter 95 933302177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103700242 ↔ P 933302177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 224, value 2. -/
theorem cell5_meet : iter 224 103700242 = iter 224 933302177 := by
  decide +kernel
/-- Cell 6 at j = 2813: u = 99 + 2813*128 = 360163, B = 207453970, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 207453970 = 1 ∧ iter 134 1867085729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207453970 ↔ P 1867085729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 1405064. -/
theorem cell6_meet : iter 50 207453970 = iter 50 1867085729 := by
  decide +kernel
/-- Cell 7 at j = 2813: u = 35 + 2813*256 = 720163, B = 414813970, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 414813970 = 1 ∧ iter 154 3733325729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414813970 ↔ P 3733325729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 7391135. -/
theorem cell7_meet : iter 28 414813970 = iter 28 3733325729 := by
  decide +kernel
/-- Cell 8 at j = 2813: u = 419 + 2813*512 = 1440675, B = 829828882, arrivals 155/79. -/
theorem cell8_arrivals :
    iter 155 829828882 = 1 ∧ iter 79 7468459937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829828882 ↔ P 7468459937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 154, value 2. -/
theorem cell8_meet : iter 154 829828882 = iter 154 7468459937 := by
  decide +kernel
/-- Cell 9 at j = 2813: u = 675 + 2813*1024 = 2881187, B = 1659563794, arrivals 145/137. -/
theorem cell9_arrivals :
    iter 145 1659563794 = 1 ∧ iter 137 14936074145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1659563794 ↔ P 14936074145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 1659563794 = iter 144 14936074145 := by
  decide +kernel
/-- Cell 10 at j = 2813: u = 163 + 2813*2048 = 5761187, B = 3318443794, arrivals 165/100. -/
theorem cell10_arrivals :
    iter 165 3318443794 = 1 ∧ iter 100 29865994145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3318443794 ↔ P 29865994145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3318443794 ≠ iter k 29865994145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2813: u = 1187 + 2813*4096 = 11523235, B = 6637383442, arrivals 142/231. -/
theorem cell11_arrivals :
    iter 142 6637383442 = 1 ∧ iter 231 59736450977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6637383442 ↔ P 59736450977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6637383442 ≠ iter k 59736450977 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2813: u = 7331 + 2813*8192 = 23051427, B = 13277622034, arrivals 91/227. -/
theorem cell12_arrivals :
    iter 91 13277622034 = 1 ∧ iter 227 119498598305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13277622034 ↔ P 119498598305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 226, value 2. -/
theorem cell12_meet : iter 226 13277622034 = iter 226 119498598305 := by
  decide +kernel
/-- Cell 13 at j = 2813: u = 3235 + 2813*16384 = 46091427, B = 26548662034, arrivals 92/233. -/
theorem cell13_arrivals :
    iter 92 26548662034 = 1 ∧ iter 233 238937958305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26548662034 ↔ P 238937958305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26548662034 ≠ iter k 238937958305 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2813: u = 11427 + 2813*32768 = 92187811, B = 53100179218, arrivals 234/234. -/
theorem cell14_arrivals :
    iter 234 53100179218 = 1 ∧ iter 234 477901612961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53100179218 ↔ P 477901612961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 108, value 770708. -/
theorem cell14_meet : iter 108 53100179218 = iter 108 477901612961 := by
  decide +kernel
/-- Cell 16 at j = 2813: u = 27811 + 2813*131072 = 368733347, B = 212390407954, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 212390407954 = 1 ∧ iter 147 1911513671585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212390407954 ↔ P 1911513671585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 122, value 1694. -/
theorem cell16_meet : iter 122 212390407954 = iter 122 1911513671585 := by
  decide +kernel
/-- Cell 17 at j = 2813: u = 224419 + 2813*262144 = 737635491, B = 424878042898, arrivals 134/210. -/
theorem cell17_arrivals :
    iter 134 424878042898 = 1 ∧ iter 210 3823902386081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424878042898 ↔ P 3823902386081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 424878042898 = iter 209 3823902386081 := by
  decide +kernel
/-- Cell 18 at j = 2813: u = 93347 + 2813*524288 = 1474915491, B = 849551322898, arrivals 149/149. -/
theorem cell18_arrivals :
    iter 149 849551322898 = 1 ∧ iter 149 7645961906081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849551322898 ↔ P 7645961906081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 112, value 9515. -/
theorem cell18_meet : iter 112 849551322898 = iter 112 7645961906081 := by
  decide +kernel
/-- Cell 28 at j = 2813: u = 409824419 + 2813*452984832 = 1274656156835, B = 734201946337042, arrivals 216/270. -/
theorem cell28_arrivals :
    iter 216 734201946337042 = 1 ∧ iter 270 6607817517033377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734201946337042 ↔ P 6607817517033377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 269, value 2. -/
theorem cell28_meet : iter 269 734201946337042 = iter 269 6607817517033377 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2813: [1, 2, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6481810 ≠ iter k 58336289 ∧
    iter k 12966418 ≠ iter k 116697761 ∧
    iter k 3318443794 ≠ iter k 29865994145 ∧
    iter k 6637383442 ≠ iter k 59736450977 ∧
    iter k 26548662034 ≠ iter k 238937958305 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2813

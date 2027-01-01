set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3720.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3720, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3720 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3720.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3720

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










/-- Cell 0 at j = 3720: u = 0 + 3720*2 = 7440, B = 4285522, arrivals 68/100. -/
theorem cell0_arrivals :
    iter 68 4285522 = 1 ∧ iter 100 38569697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4285522 ↔ P 38569697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 4285522 = iter 99 38569697 := by
  decide +kernel
/-- Cell 1 at j = 3720: u = 1 + 3720*4 = 14881, B = 8571538, arrivals 101/85. -/
theorem cell1_arrivals :
    iter 101 8571538 = 1 ∧ iter 85 77143841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8571538 ↔ P 77143841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 8571538 = iter 100 77143841 := by
  decide +kernel
/-- Cell 2 at j = 3720: u = 7 + 3720*8 = 29767, B = 17145874, arrivals 94/178. -/
theorem cell2_arrivals :
    iter 94 17145874 = 1 ∧ iter 178 154312865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17145874 ↔ P 154312865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 17145874 = iter 177 154312865 := by
  decide +kernel
/-- Cell 3 at j = 3720: u = 11 + 3720*16 = 59531, B = 34289938, arrivals 160/190. -/
theorem cell3_arrivals :
    iter 160 34289938 = 1 ∧ iter 190 308609441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34289938 ↔ P 308609441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 189, value 2. -/
theorem cell3_meet : iter 189 34289938 = iter 189 308609441 := by
  decide +kernel
/-- Cell 4 at j = 3720: u = 19 + 3720*32 = 119059, B = 68578066, arrivals 88/161. -/
theorem cell4_arrivals :
    iter 88 68578066 = 1 ∧ iter 161 617202593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68578066 ↔ P 617202593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68578066 ≠ iter k 617202593 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3720: u = 3 + 3720*64 = 238083, B = 137135890, arrivals 105/97. -/
theorem cell5_arrivals :
    iter 105 137135890 = 1 ∧ iter 97 1234223009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137135890 ↔ P 1234223009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 104, value 2. -/
theorem cell5_meet : iter 104 137135890 = iter 104 1234223009 := by
  decide +kernel
/-- Cell 6 at j = 3720: u = 99 + 3720*128 = 476259, B = 274325266, arrivals 144/90. -/
theorem cell6_arrivals :
    iter 144 274325266 = 1 ∧ iter 90 2468927393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274325266 ↔ P 2468927393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 274325266 = iter 143 2468927393 := by
  decide +kernel
/-- Cell 7 at j = 3720: u = 35 + 3720*256 = 952355, B = 548556562, arrivals 75/75. -/
theorem cell7_arrivals :
    iter 75 548556562 = 1 ∧ iter 75 4937009057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548556562 ↔ P 4937009057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54917597. -/
theorem cell7_meet : iter 16 548556562 = iter 16 4937009057 := by
  decide +kernel
/-- Cell 8 at j = 3720: u = 419 + 3720*512 = 1905059, B = 1097314066, arrivals 398/398. -/
theorem cell8_arrivals :
    iter 398 1097314066 = 1 ∧ iter 398 9875826593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097314066 ↔ P 9875826593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 82391483. -/
theorem cell8_meet : iter 18 1097314066 = iter 18 9875826593 := by
  decide +kernel
/-- Cell 9 at j = 3720: u = 675 + 3720*1024 = 3809955, B = 2194534162, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 2194534162 = 1 ∧ iter 101 19750807457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2194534162 ↔ P 19750807457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 46343225. -/
theorem cell9_meet : iter 23 2194534162 = iter 23 19750807457 := by
  decide +kernel
/-- Cell 10 at j = 3720: u = 163 + 3720*2048 = 7618723, B = 4388384530, arrivals 78/205. -/
theorem cell10_arrivals :
    iter 78 4388384530 = 1 ∧ iter 205 39495460769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4388384530 ↔ P 39495460769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4388384530 ≠ iter k 39495460769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3720: u = 1187 + 3720*4096 = 15238307, B = 8777264914, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 8777264914 = 1 ∧ iter 111 78995384225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8777264914 ↔ P 78995384225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 31313891. -/
theorem cell11_meet : iter 43 8777264914 = iter 43 78995384225 := by
  decide +kernel
/-- Cell 12 at j = 3720: u = 7331 + 3720*8192 = 30481571, B = 17557384978, arrivals 104/150. -/
theorem cell12_arrivals :
    iter 104 17557384978 = 1 ∧ iter 150 158016464801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17557384978 ↔ P 158016464801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 17557384978 = iter 149 158016464801 := by
  decide +kernel
/-- Cell 13 at j = 3720: u = 3235 + 3720*16384 = 60951715, B = 35108187922, arrivals 200/151. -/
theorem cell13_arrivals :
    iter 200 35108187922 = 1 ∧ iter 151 315973691297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35108187922 ↔ P 315973691297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35108187922 ≠ iter k 315973691297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3720: u = 11427 + 3720*32768 = 121908387, B = 70219230994, arrivals 114/114. -/
theorem cell14_arrivals :
    iter 114 70219230994 = 1 ∧ iter 114 631973078945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70219230994 ↔ P 631973078945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 703778969. -/
theorem cell14_meet : iter 32 70219230994 = iter 32 631973078945 := by
  decide +kernel
/-- Cell 16 at j = 3720: u = 27811 + 3720*131072 = 487615651, B = 280866615058, arrivals 116/154. -/
theorem cell16_arrivals :
    iter 116 280866615058 = 1 ∧ iter 154 2527799535521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280866615058 ↔ P 2527799535521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 153, value 2. -/
theorem cell16_meet : iter 153 280866615058 = iter 153 2527799535521 := by
  decide +kernel
/-- Cell 17 at j = 3720: u = 224419 + 3720*262144 = 975400099, B = 561830457106, arrivals 155/258. -/
theorem cell17_arrivals :
    iter 155 561830457106 = 1 ∧ iter 258 5056474113953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561830457106 ↔ P 5056474113953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 561830457106 ≠ iter k 5056474113953 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3720: u = 93347 + 3720*524288 = 1950444707, B = 1123456151314, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 1123456151314 = 1 ∧ iter 118 10111105361825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1123456151314 ↔ P 10111105361825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 41750597. -/
theorem cell18_meet : iter 48 1123456151314 = iter 48 10111105361825 := by
  decide +kernel
/-- Cell 28 at j = 3720: u = 409824419 + 3720*452984832 = 1685513399459, B = 970855718088466, arrivals 210/199. -/
theorem cell28_arrivals :
    iter 210 970855718088466 = 1 ∧ iter 199 8737701462796193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970855718088466 ↔ P 8737701462796193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 970855718088466 ≠ iter k 8737701462796193 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3720: [4, 10, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 68578066 ≠ iter k 617202593 ∧
    iter k 4388384530 ≠ iter k 39495460769 ∧
    iter k 35108187922 ≠ iter k 315973691297 ∧
    iter k 561830457106 ≠ iter k 5056474113953 ∧
    iter k 970855718088466 ≠ iter k 8737701462796193 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3720

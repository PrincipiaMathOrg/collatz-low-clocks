set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 900.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 900, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 900 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 900.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ900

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










/-- Cell 0 at j = 900: u = 0 + 900*2 = 1800, B = 1036882, arrivals 120/90. -/
theorem cell0_arrivals :
    iter 120 1036882 = 1 ∧ iter 90 9331937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036882 ↔ P 9331937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 1036882 = iter 119 9331937 := by
  decide +kernel
/-- Cell 1 at j = 900: u = 1 + 900*4 = 3601, B = 2074258, arrivals 56/91. -/
theorem cell1_arrivals :
    iter 56 2074258 = 1 ∧ iter 91 18668321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2074258 ↔ P 18668321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2074258 ≠ iter k 18668321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 900: u = 7 + 900*8 = 7207, B = 4151314, arrivals 130/138. -/
theorem cell2_arrivals :
    iter 130 4151314 = 1 ∧ iter 138 37361825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4151314 ↔ P 37361825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 4151314 = iter 137 37361825 := by
  decide +kernel
/-- Cell 3 at j = 900: u = 11 + 900*16 = 14411, B = 8300818, arrivals 139/207. -/
theorem cell3_arrivals :
    iter 139 8300818 = 1 ∧ iter 207 74707361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8300818 ↔ P 74707361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 206, value 2. -/
theorem cell3_meet : iter 206 8300818 = iter 206 74707361 := by
  decide +kernel
/-- Cell 4 at j = 900: u = 19 + 900*32 = 28819, B = 16599826, arrivals 59/94. -/
theorem cell4_arrivals :
    iter 59 16599826 = 1 ∧ iter 94 149398433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16599826 ↔ P 149398433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16599826 ≠ iter k 149398433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 900: u = 3 + 900*64 = 57603, B = 33179410, arrivals 198/109. -/
theorem cell5_arrivals :
    iter 198 33179410 = 1 ∧ iter 109 298614689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33179410 ↔ P 298614689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 33179410 ≠ iter k 298614689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 900: u = 99 + 900*128 = 115299, B = 66412306, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 66412306 = 1 ∧ iter 134 597710753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66412306 ↔ P 597710753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 147917. -/
theorem cell6_meet : iter 31 66412306 = iter 31 597710753 := by
  decide +kernel
/-- Cell 7 at j = 900: u = 35 + 900*256 = 230435, B = 132730642, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 132730642 = 1 ∧ iter 135 1194575777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132730642 ↔ P 1194575777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13288052. -/
theorem cell7_meet : iter 16 132730642 = iter 16 1194575777 := by
  decide +kernel
/-- Cell 8 at j = 900: u = 419 + 900*512 = 461219, B = 265662226, arrivals 136/144. -/
theorem cell8_arrivals :
    iter 136 265662226 = 1 ∧ iter 144 2390960033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265662226 ↔ P 2390960033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 143, value 2. -/
theorem cell8_meet : iter 143 265662226 = iter 143 2390960033 := by
  decide +kernel
/-- Cell 9 at j = 900: u = 675 + 900*1024 = 922275, B = 531230482, arrivals 113/145. -/
theorem cell9_arrivals :
    iter 113 531230482 = 1 ∧ iter 145 4781074337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531230482 ↔ P 4781074337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 531230482 = iter 144 4781074337 := by
  decide +kernel
/-- Cell 10 at j = 900: u = 163 + 900*2048 = 1843363, B = 1061777170, arrivals 92/222. -/
theorem cell10_arrivals :
    iter 92 1061777170 = 1 ∧ iter 222 9555994529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061777170 ↔ P 9555994529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 1061777170 = iter 221 9555994529 := by
  decide +kernel
/-- Cell 11 at j = 900: u = 1187 + 900*4096 = 3687587, B = 2124050194, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 2124050194 = 1 ∧ iter 177 19116451745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2124050194 ↔ P 19116451745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 505757. -/
theorem cell11_meet : iter 58 2124050194 = iter 58 19116451745 := by
  decide +kernel
/-- Cell 12 at j = 900: u = 7331 + 900*8192 = 7380131, B = 4250955538, arrivals 197/216. -/
theorem cell12_arrivals :
    iter 197 4250955538 = 1 ∧ iter 216 38258599841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4250955538 ↔ P 38258599841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4250955538 ≠ iter k 38258599841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 900: u = 3235 + 900*16384 = 14748835, B = 8495329042, arrivals 179/179. -/
theorem cell13_arrivals :
    iter 179 8495329042 = 1 ∧ iter 179 76457961377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8495329042 ↔ P 76457961377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 4045637. -/
theorem cell13_meet : iter 57 8495329042 = iter 57 76457961377 := by
  decide +kernel
/-- Cell 14 at j = 900: u = 11427 + 900*32768 = 29502627, B = 16993513234, arrivals 123/134. -/
theorem cell14_arrivals :
    iter 123 16993513234 = 1 ∧ iter 134 152941619105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16993513234 ↔ P 152941619105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16993513234 ≠ iter k 152941619105 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 900: u = 27811 + 900*131072 = 117992611, B = 67963744018, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 67963744018 = 1 ∧ iter 136 611673696161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67963744018 ↔ P 611673696161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 107, value 8120. -/
theorem cell16_meet : iter 107 67963744018 = iter 107 611673696161 := by
  decide +kernel
/-- Cell 17 at j = 900: u = 224419 + 900*262144 = 236154019, B = 136024715026, arrivals 145/121. -/
theorem cell17_arrivals :
    iter 145 136024715026 = 1 ∧ iter 121 1224222435233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136024715026 ↔ P 1224222435233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 136024715026 = iter 144 1224222435233 := by
  decide +kernel
/-- Cell 18 at j = 900: u = 93347 + 900*524288 = 471952547, B = 271844667154, arrivals 203/203. -/
theorem cell18_arrivals :
    iter 203 271844667154 = 1 ∧ iter 203 2446602004385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271844667154 ↔ P 2446602004385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 30720890. -/
theorem cell18_meet : iter 67 271844667154 = iter 67 2446602004385 := by
  decide +kernel
/-- Cell 28 at j = 900: u = 409824419 + 900*452984832 = 408096173219, B = 235063395774226, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 235063395774226 = 1 ∧ iter 235 2115570561968033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235063395774226 ↔ P 2115570561968033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 149, value 200360. -/
theorem cell28_meet : iter 149 235063395774226 = iter 149 2115570561968033 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 900: [1, 4, 5, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2074258 ≠ iter k 18668321 ∧
    iter k 16599826 ≠ iter k 149398433 ∧
    iter k 33179410 ≠ iter k 298614689 ∧
    iter k 4250955538 ≠ iter k 38258599841 ∧
    iter k 16993513234 ≠ iter k 152941619105 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ900

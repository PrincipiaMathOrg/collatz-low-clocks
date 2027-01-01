set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 708.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 708, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 708 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 708.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ708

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










/-- Cell 0 at j = 708: u = 0 + 708*2 = 1416, B = 815698, arrivals 126/96. -/
theorem cell0_arrivals :
    iter 126 815698 = 1 ∧ iter 96 7341281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815698 ↔ P 7341281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 815698 = iter 125 7341281 := by
  decide +kernel
/-- Cell 1 at j = 708: u = 1 + 708*4 = 2833, B = 1631890, arrivals 62/78. -/
theorem cell1_arrivals :
    iter 62 1631890 = 1 ∧ iter 78 14687009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1631890 ↔ P 14687009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 77, value 2. -/
theorem cell1_meet : iter 77 1631890 = iter 77 14687009 := by
  decide +kernel
/-- Cell 2 at j = 708: u = 7 + 708*8 = 5671, B = 3266578, arrivals 117/117. -/
theorem cell2_arrivals :
    iter 117 3266578 = 1 ∧ iter 117 29399201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3266578 ↔ P 29399201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 20, value 183953. -/
theorem cell2_meet : iter 20 3266578 = iter 20 29399201 := by
  decide +kernel
/-- Cell 3 at j = 708: u = 11 + 708*16 = 11339, B = 6531346, arrivals 83/145. -/
theorem cell3_arrivals :
    iter 83 6531346 = 1 ∧ iter 145 58782113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6531346 ↔ P 58782113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 6531346 = iter 144 58782113 := by
  decide +kernel
/-- Cell 4 at j = 708: u = 19 + 708*32 = 22675, B = 13060882, arrivals 138/81. -/
theorem cell4_arrivals :
    iter 138 13060882 = 1 ∧ iter 81 117547937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13060882 ↔ P 117547937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13060882 ≠ iter k 117547937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 708: u = 3 + 708*64 = 45315, B = 26101522, arrivals 139/131. -/
theorem cell5_arrivals :
    iter 139 26101522 = 1 ∧ iter 131 234913697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26101522 ↔ P 234913697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 26101522 = iter 138 234913697 := by
  decide +kernel
/-- Cell 6 at j = 708: u = 99 + 708*128 = 90723, B = 52256530, arrivals 121/121. -/
theorem cell6_arrivals :
    iter 121 52256530 = 1 ∧ iter 121 470308769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52256530 ↔ P 470308769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 1862210. -/
theorem cell6_meet : iter 27 52256530 = iter 27 470308769 := by
  decide +kernel
/-- Cell 7 at j = 708: u = 35 + 708*256 = 181283, B = 104419090, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 104419090 = 1 ∧ iter 141 939771809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104419090 ↔ P 939771809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10453700. -/
theorem cell7_meet : iter 16 104419090 = iter 16 939771809 := by
  decide +kernel
/-- Cell 8 at j = 708: u = 419 + 708*512 = 362915, B = 209039122, arrivals 85/85. -/
theorem cell8_arrivals :
    iter 85 209039122 = 1 ∧ iter 85 1881352097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209039122 ↔ P 1881352097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 4190231. -/
theorem cell8_meet : iter 31 209039122 = iter 31 1881352097 := by
  decide +kernel
/-- Cell 9 at j = 708: u = 675 + 708*1024 = 725667, B = 417984274, arrivals 89/124. -/
theorem cell9_arrivals :
    iter 89 417984274 = 1 ∧ iter 124 3761858465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417984274 ↔ P 3761858465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 417984274 ≠ iter k 3761858465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 708: u = 163 + 708*2048 = 1450147, B = 835284754, arrivals 87/128. -/
theorem cell10_arrivals :
    iter 87 835284754 = 1 ∧ iter 128 7517562785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835284754 ↔ P 7517562785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 835284754 ≠ iter k 7517562785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 708: u = 1187 + 708*4096 = 2901155, B = 1671065362, arrivals 107/126. -/
theorem cell11_arrivals :
    iter 107 1671065362 = 1 ∧ iter 126 15039588257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1671065362 ↔ P 15039588257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1671065362 ≠ iter k 15039588257 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 708: u = 7331 + 708*8192 = 5807267, B = 3344985874, arrivals 157/154. -/
theorem cell12_arrivals :
    iter 157 3344985874 = 1 ∧ iter 154 30104872865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3344985874 ↔ P 30104872865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3344985874 ≠ iter k 30104872865 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 708: u = 3235 + 708*16384 = 11603107, B = 6683389714, arrivals 131/155. -/
theorem cell13_arrivals :
    iter 131 6683389714 = 1 ∧ iter 155 60150507425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6683389714 ↔ P 60150507425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 2. -/
theorem cell13_meet : iter 154 6683389714 = iter 154 60150507425 := by
  decide +kernel
/-- Cell 14 at j = 708: u = 11427 + 708*32768 = 23211171, B = 13369634578, arrivals 110/194. -/
theorem cell14_arrivals :
    iter 110 13369634578 = 1 ∧ iter 194 120326711201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13369634578 ↔ P 120326711201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 193, value 2. -/
theorem cell14_meet : iter 193 13369634578 = iter 193 120326711201 := by
  decide +kernel
/-- Cell 16 at j = 708: u = 27811 + 708*131072 = 92826787, B = 53468229394, arrivals 131/161. -/
theorem cell16_arrivals :
    iter 131 53468229394 = 1 ∧ iter 161 481214064545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53468229394 ↔ P 481214064545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 160, value 2. -/
theorem cell16_meet : iter 160 53468229394 = iter 160 481214064545 := by
  decide +kernel
/-- Cell 17 at j = 708: u = 224419 + 708*262144 = 185822371, B = 107033685778, arrivals 159/151. -/
theorem cell17_arrivals :
    iter 159 107033685778 = 1 ∧ iter 151 963303172001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107033685778 ↔ P 963303172001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 107033685778 = iter 158 963303172001 := by
  decide +kernel
/-- Cell 18 at j = 708: u = 93347 + 708*524288 = 371289251, B = 213862608658, arrivals 190/133. -/
theorem cell18_arrivals :
    iter 190 213862608658 = 1 ∧ iter 133 1924763477921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213862608658 ↔ P 1924763477921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 213862608658 ≠ iter k 1924763477921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 708: u = 409824419 + 708*452984832 = 321123085475, B = 184966897233682, arrivals 301/279. -/
theorem cell28_arrivals :
    iter 301 184966897233682 = 1 ∧ iter 279 1664702075103137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184966897233682 ↔ P 1664702075103137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 300, value 2. -/
theorem cell28_meet : iter 300 184966897233682 = iter 300 1664702075103137 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 708: [4, 9, 10, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13060882 ≠ iter k 117547937 ∧
    iter k 417984274 ≠ iter k 3761858465 ∧
    iter k 835284754 ≠ iter k 7517562785 ∧
    iter k 1671065362 ≠ iter k 15039588257 ∧
    iter k 3344985874 ≠ iter k 30104872865 ∧
    iter k 213862608658 ≠ iter k 1924763477921 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ708

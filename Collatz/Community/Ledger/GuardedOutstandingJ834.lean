set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 834.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 834, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 834 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 834.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ834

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










/-- Cell 0 at j = 834: u = 0 + 834*2 = 1668, B = 960850, arrivals 82/150. -/
theorem cell0_arrivals :
    iter 82 960850 = 1 ∧ iter 150 8647649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960850 ↔ P 8647649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 960850 = iter 149 8647649 := by
  decide +kernel
/-- Cell 1 at j = 834: u = 1 + 834*4 = 3337, B = 1922194, arrivals 113/113. -/
theorem cell1_arrivals :
    iter 113 1922194 = 1 ∧ iter 113 17299745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1922194 ↔ P 17299745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 4817. -/
theorem cell1_meet : iter 34 1922194 = iter 34 17299745 := by
  decide +kernel
/-- Cell 2 at j = 834: u = 7 + 834*8 = 6679, B = 3847186, arrivals 84/160. -/
theorem cell2_arrivals :
    iter 84 3847186 = 1 ∧ iter 160 34624673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3847186 ↔ P 34624673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 3847186 = iter 159 34624673 := by
  decide +kernel
/-- Cell 3 at j = 834: u = 11 + 834*16 = 13355, B = 7692562, arrivals 69/115. -/
theorem cell3_arrivals :
    iter 69 7692562 = 1 ∧ iter 115 69233057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7692562 ↔ P 69233057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 7692562 = iter 114 69233057 := by
  decide +kernel
/-- Cell 4 at j = 834: u = 19 + 834*32 = 26707, B = 15383314, arrivals 89/138. -/
theorem cell4_arrivals :
    iter 89 15383314 = 1 ∧ iter 138 138449825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15383314 ↔ P 138449825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15383314 ≠ iter k 138449825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 834: u = 3 + 834*64 = 53379, B = 30746386, arrivals 136/228. -/
theorem cell5_arrivals :
    iter 136 30746386 = 1 ∧ iter 228 276717473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30746386 ↔ P 276717473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 227, value 2. -/
theorem cell5_meet : iter 227 30746386 = iter 227 276717473 := by
  decide +kernel
/-- Cell 6 at j = 834: u = 99 + 834*128 = 106851, B = 61546258, arrivals 140/88. -/
theorem cell6_arrivals :
    iter 140 61546258 = 1 ∧ iter 88 553916321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61546258 ↔ P 553916321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 61546258 = iter 139 553916321 := by
  decide +kernel
/-- Cell 7 at j = 834: u = 35 + 834*256 = 213539, B = 122998546, arrivals 100/89. -/
theorem cell7_arrivals :
    iter 100 122998546 = 1 ∧ iter 89 1106986913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122998546 ↔ P 1106986913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 122998546 ≠ iter k 1106986913 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 834: u = 419 + 834*512 = 427427, B = 246198034, arrivals 231/63. -/
theorem cell8_arrivals :
    iter 231 246198034 = 1 ∧ iter 63 2215782305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246198034 ↔ P 2215782305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 230, value 2. -/
theorem cell8_meet : iter 230 246198034 = iter 230 2215782305 := by
  decide +kernel
/-- Cell 9 at j = 834: u = 675 + 834*1024 = 854691, B = 492302098, arrivals 129/94. -/
theorem cell9_arrivals :
    iter 129 492302098 = 1 ∧ iter 94 4430718881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492302098 ↔ P 4430718881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 492302098 ≠ iter k 4430718881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 834: u = 163 + 834*2048 = 1708195, B = 983920402, arrivals 111/130. -/
theorem cell10_arrivals :
    iter 111 983920402 = 1 ∧ iter 130 8855283617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983920402 ↔ P 8855283617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 983920402 ≠ iter k 8855283617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 834: u = 1187 + 834*4096 = 3417251, B = 1968336658, arrivals 169/161. -/
theorem cell11_arrivals :
    iter 169 1968336658 = 1 ∧ iter 161 17715029921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1968336658 ↔ P 17715029921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 1968336658 = iter 168 17715029921 := by
  decide +kernel
/-- Cell 12 at j = 834: u = 7331 + 834*8192 = 6839459, B = 3939528466, arrivals 208/151. -/
theorem cell12_arrivals :
    iter 208 3939528466 = 1 ∧ iter 151 35455756193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3939528466 ↔ P 35455756193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3939528466 ≠ iter k 35455756193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 834: u = 3235 + 834*16384 = 13667491, B = 7872474898, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 7872474898 = 1 ∧ iter 133 70852274081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7872474898 ↔ P 70852274081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 101, value 6689. -/
theorem cell13_meet : iter 101 7872474898 = iter 101 70852274081 := by
  decide +kernel
/-- Cell 14 at j = 834: u = 11427 + 834*32768 = 27339939, B = 15747804946, arrivals 80/148. -/
theorem cell14_arrivals :
    iter 80 15747804946 = 1 ∧ iter 148 141730244513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15747804946 ↔ P 141730244513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 147, value 2. -/
theorem cell14_meet : iter 147 15747804946 = iter 147 141730244513 := by
  decide +kernel
/-- Cell 16 at j = 834: u = 27811 + 834*131072 = 109341859, B = 62980910866, arrivals 150/239. -/
theorem cell16_arrivals :
    iter 150 62980910866 = 1 ∧ iter 239 566828197793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62980910866 ↔ P 566828197793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 62980910866 ≠ iter k 566828197793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 834: u = 224419 + 834*262144 = 218852515, B = 126059048722, arrivals 175/118. -/
theorem cell17_arrivals :
    iter 175 126059048722 = 1 ∧ iter 118 1134531438497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126059048722 ↔ P 1134531438497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 126059048722 ≠ iter k 1134531438497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 834: u = 93347 + 834*524288 = 437349539, B = 251913334546, arrivals 168/279. -/
theorem cell18_arrivals :
    iter 168 251913334546 = 1 ∧ iter 279 2267220010913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251913334546 ↔ P 2267220010913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 251913334546 ≠ iter k 2267220010913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 834: u = 409824419 + 834*452984832 = 378199174307, B = 217842724400914, arrivals 265/189. -/
theorem cell28_arrivals :
    iter 265 217842724400914 = 1 ∧ iter 189 1960584519608225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217842724400914 ↔ P 1960584519608225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 264, value 2. -/
theorem cell28_meet : iter 264 217842724400914 = iter 264 1960584519608225 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 834: [4, 7, 9, 10, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15383314 ≠ iter k 138449825 ∧
    iter k 122998546 ≠ iter k 1106986913 ∧
    iter k 492302098 ≠ iter k 4430718881 ∧
    iter k 983920402 ≠ iter k 8855283617 ∧
    iter k 3939528466 ≠ iter k 35455756193 ∧
    iter k 62980910866 ≠ iter k 566828197793 ∧
    iter k 126059048722 ≠ iter k 1134531438497 ∧
    iter k 251913334546 ≠ iter k 2267220010913 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ834

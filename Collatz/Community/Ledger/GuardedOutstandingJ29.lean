set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 29.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 29, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 29 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 29.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ29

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










/-- Cell 0 at j = 29: u = 0 + 29*2 = 58, B = 33490, arrivals 74/150. -/
theorem cell0_arrivals :
    iter 74 33490 = 1 ∧ iter 150 301409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33490 ↔ P 301409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 33490 = iter 149 301409 := by
  decide +kernel
/-- Cell 1 at j = 29: u = 1 + 29*4 = 117, B = 67474, arrivals 48/151. -/
theorem cell1_arrivals :
    iter 48 67474 = 1 ∧ iter 151 607265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67474 ↔ P 607265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 67474 ≠ iter k 607265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 29: u = 7 + 29*8 = 239, B = 137746, arrivals 114/95. -/
theorem cell2_arrivals :
    iter 114 137746 = 1 ∧ iter 95 1239713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137746 ↔ P 1239713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 137746 ≠ iter k 1239713 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 29: u = 11 + 29*16 = 475, B = 273682, arrivals 107/115. -/
theorem cell3_arrivals :
    iter 107 273682 = 1 ∧ iter 115 2463137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273682 ↔ P 2463137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 273682 = iter 114 2463137 := by
  decide +kernel
/-- Cell 4 at j = 29: u = 19 + 29*32 = 947, B = 545554, arrivals 135/181. -/
theorem cell4_arrivals :
    iter 135 545554 = 1 ∧ iter 181 4909985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545554 ↔ P 4909985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 180, value 2. -/
theorem cell4_meet : iter 180 545554 = iter 180 4909985 := by
  decide +kernel
/-- Cell 5 at j = 29: u = 3 + 29*64 = 1859, B = 1070866, arrivals 98/82. -/
theorem cell5_arrivals :
    iter 98 1070866 = 1 ∧ iter 82 9637793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070866 ↔ P 9637793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 97, value 2. -/
theorem cell5_meet : iter 97 1070866 = iter 97 9637793 := by
  decide +kernel
/-- Cell 6 at j = 29: u = 99 + 29*128 = 3811, B = 2195218, arrivals 64/156. -/
theorem cell6_arrivals :
    iter 64 2195218 = 1 ∧ iter 156 19756961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2195218 ↔ P 19756961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 155, value 2. -/
theorem cell6_meet : iter 155 2195218 = iter 155 19756961 := by
  decide +kernel
/-- Cell 7 at j = 29: u = 35 + 29*256 = 7459, B = 4296466, arrivals 84/81. -/
theorem cell7_arrivals :
    iter 84 4296466 = 1 ∧ iter 81 38668193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4296466 ↔ P 38668193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 4296466 ≠ iter k 38668193 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 29: u = 419 + 29*512 = 15267, B = 8793874, arrivals 101/139. -/
theorem cell8_arrivals :
    iter 101 8793874 = 1 ∧ iter 139 79144865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8793874 ↔ P 79144865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 138, value 2. -/
theorem cell8_meet : iter 138 8793874 = iter 138 79144865 := by
  decide +kernel
/-- Cell 9 at j = 29: u = 675 + 29*1024 = 30371, B = 17493778, arrivals 159/140. -/
theorem cell9_arrivals :
    iter 159 17493778 = 1 ∧ iter 140 157444001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17493778 ↔ P 157444001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 17493778 ≠ iter k 157444001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 29: u = 163 + 29*2048 = 59555, B = 34303762, arrivals 122/160. -/
theorem cell10_arrivals :
    iter 122 34303762 = 1 ∧ iter 160 308733857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34303762 ↔ P 308733857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 34303762 = iter 159 308733857 := by
  decide +kernel
/-- Cell 11 at j = 29: u = 1187 + 29*4096 = 119971, B = 69103378, arrivals 180/137. -/
theorem cell11_arrivals :
    iter 180 69103378 = 1 ∧ iter 137 621930401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69103378 ↔ P 621930401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 69103378 ≠ iter k 621930401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 29: u = 7331 + 29*8192 = 244899, B = 141061906, arrivals 162/181. -/
theorem cell12_arrivals :
    iter 162 141061906 = 1 ∧ iter 181 1269557153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141061906 ↔ P 1269557153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 141061906 ≠ iter k 1269557153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 29: u = 3235 + 29*16384 = 478371, B = 275541778, arrivals 63/228. -/
theorem cell13_arrivals :
    iter 63 275541778 = 1 ∧ iter 228 2479876001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275541778 ↔ P 2479876001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 275541778 ≠ iter k 2479876001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 29: u = 11427 + 29*32768 = 961699, B = 553938706, arrivals 88/126. -/
theorem cell14_arrivals :
    iter 88 553938706 = 1 ∧ iter 126 4985448353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553938706 ↔ P 4985448353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 125, value 2. -/
theorem cell14_meet : iter 125 553938706 = iter 125 4985448353 := by
  decide +kernel
/-- Cell 16 at j = 29: u = 27811 + 29*131072 = 3828899, B = 2205445906, arrivals 166/147. -/
theorem cell16_arrivals :
    iter 166 2205445906 = 1 ∧ iter 147 19849013153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2205445906 ↔ P 19849013153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 2205445906 ≠ iter k 19849013153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 29: u = 224419 + 29*262144 = 7826595, B = 4508118802, arrivals 110/167. -/
theorem cell17_arrivals :
    iter 110 4508118802 = 1 ∧ iter 167 40573069217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4508118802 ↔ P 40573069217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 4508118802 ≠ iter k 40573069217 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 29: u = 93347 + 29*524288 = 15297699, B = 8811474706, arrivals 130/168. -/
theorem cell18_arrivals :
    iter 130 8811474706 = 1 ∧ iter 168 79303272353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8811474706 ↔ P 79303272353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 167, value 2. -/
theorem cell18_meet : iter 167 8811474706 = iter 167 79303272353 := by
  decide +kernel
/-- Cell 28 at j = 29: u = 409824419 + 29*452984832 = 13546384547, B = 7802717499154, arrivals 116/181. -/
theorem cell28_arrivals :
    iter 116 7802717499154 = 1 ∧ iter 181 70224457492385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7802717499154 ↔ P 70224457492385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 7802717499154 ≠ iter k 70224457492385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 29: [1, 2, 7, 9, 11, 12, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 67474 ≠ iter k 607265 ∧
    iter k 137746 ≠ iter k 1239713 ∧
    iter k 4296466 ≠ iter k 38668193 ∧
    iter k 17493778 ≠ iter k 157444001 ∧
    iter k 69103378 ≠ iter k 621930401 ∧
    iter k 141061906 ≠ iter k 1269557153 ∧
    iter k 275541778 ≠ iter k 2479876001 ∧
    iter k 2205445906 ≠ iter k 19849013153 ∧
    iter k 4508118802 ≠ iter k 40573069217 ∧
    iter k 7802717499154 ≠ iter k 70224457492385 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ29

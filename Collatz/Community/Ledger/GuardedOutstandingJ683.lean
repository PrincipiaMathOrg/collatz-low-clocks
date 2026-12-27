set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 683.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 683, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 683 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 683.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ683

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










/-- Cell 0 at j = 683: u = 0 + 683*2 = 1366, B = 786898, arrivals 145/88. -/
theorem cell0_arrivals :
    iter 145 786898 = 1 ∧ iter 88 7082081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786898 ↔ P 7082081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 786898 ≠ iter k 7082081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 683: u = 1 + 683*4 = 2733, B = 1574290, arrivals 43/127. -/
theorem cell1_arrivals :
    iter 43 1574290 = 1 ∧ iter 127 14168609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1574290 ↔ P 14168609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 1574290 = iter 126 14168609 := by
  decide +kernel
/-- Cell 2 at j = 683: u = 7 + 683*8 = 5471, B = 3151378, arrivals 90/90. -/
theorem cell2_arrivals :
    iter 90 3151378 = 1 ∧ iter 90 28362401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3151378 ↔ P 28362401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 23, value 199649. -/
theorem cell2_meet : iter 23 3151378 = iter 23 28362401 := by
  decide +kernel
/-- Cell 3 at j = 683: u = 11 + 683*16 = 10939, B = 6300946, arrivals 72/121. -/
theorem cell3_arrivals :
    iter 72 6300946 = 1 ∧ iter 121 56708513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6300946 ↔ P 56708513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6300946 ≠ iter k 56708513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 683: u = 19 + 683*32 = 21875, B = 12600082, arrivals 149/149. -/
theorem cell4_arrivals :
    iter 149 12600082 = 1 ∧ iter 149 113400737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12600082 ↔ P 113400737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 67, value 12818. -/
theorem cell4_meet : iter 67 12600082 = iter 67 113400737 := by
  decide +kernel
/-- Cell 5 at j = 683: u = 3 + 683*64 = 43715, B = 25179922, arrivals 93/196. -/
theorem cell5_arrivals :
    iter 93 25179922 = 1 ∧ iter 196 226619297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25179922 ↔ P 226619297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 25179922 ≠ iter k 226619297 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 683: u = 99 + 683*128 = 87523, B = 50413330, arrivals 89/67. -/
theorem cell6_arrivals :
    iter 89 50413330 = 1 ∧ iter 67 453719969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50413330 ↔ P 453719969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 88, value 2. -/
theorem cell6_meet : iter 88 50413330 = iter 88 453719969 := by
  decide +kernel
/-- Cell 7 at j = 683: u = 35 + 683*256 = 174883, B = 100732690, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 100732690 = 1 ∧ iter 152 906594209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100732690 ↔ P 906594209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 51053510. -/
theorem cell7_meet : iter 20 100732690 = iter 20 906594209 := by
  decide +kernel
/-- Cell 8 at j = 683: u = 419 + 683*512 = 350115, B = 201666322, arrivals 107/115. -/
theorem cell8_arrivals :
    iter 107 201666322 = 1 ∧ iter 115 1814996897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201666322 ↔ P 1814996897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 114, value 2. -/
theorem cell8_meet : iter 114 201666322 = iter 114 1814996897 := by
  decide +kernel
/-- Cell 9 at j = 683: u = 675 + 683*1024 = 700067, B = 403238674, arrivals 97/154. -/
theorem cell9_arrivals :
    iter 97 403238674 = 1 ∧ iter 154 3629148065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403238674 ↔ P 3629148065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 403238674 ≠ iter k 3629148065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 683: u = 163 + 683*2048 = 1398947, B = 805793554, arrivals 201/98. -/
theorem cell10_arrivals :
    iter 201 805793554 = 1 ∧ iter 98 7252141985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805793554 ↔ P 7252141985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 805793554 ≠ iter k 7252141985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 683: u = 1187 + 683*4096 = 2798755, B = 1612082962, arrivals 202/194. -/
theorem cell11_arrivals :
    iter 202 1612082962 = 1 ∧ iter 194 14508746657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1612082962 ↔ P 14508746657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 1612082962 = iter 201 14508746657 := by
  decide +kernel
/-- Cell 12 at j = 683: u = 7331 + 683*8192 = 5602467, B = 3227021074, arrivals 165/195. -/
theorem cell12_arrivals :
    iter 165 3227021074 = 1 ∧ iter 195 29043189665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3227021074 ↔ P 29043189665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 3227021074 = iter 194 29043189665 := by
  decide +kernel
/-- Cell 13 at j = 683: u = 3235 + 683*16384 = 11193507, B = 6447460114, arrivals 242/242. -/
theorem cell13_arrivals :
    iter 242 6447460114 = 1 ∧ iter 242 58027141025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6447460114 ↔ P 58027141025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 92, value 103862. -/
theorem cell13_meet : iter 92 6447460114 = iter 92 58027141025 := by
  decide +kernel
/-- Cell 14 at j = 683: u = 11427 + 683*32768 = 22391971, B = 12897775378, arrivals 205/205. -/
theorem cell14_arrivals :
    iter 205 12897775378 = 1 ∧ iter 205 116079978401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12897775378 ↔ P 116079978401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 88, value 1108091. -/
theorem cell14_meet : iter 88 12897775378 = iter 88 116079978401 := by
  decide +kernel
/-- Cell 16 at j = 683: u = 27811 + 683*131072 = 89549987, B = 51580792594, arrivals 134/104. -/
theorem cell16_arrivals :
    iter 134 51580792594 = 1 ∧ iter 104 464227133345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51580792594 ↔ P 464227133345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 133, value 2. -/
theorem cell16_meet : iter 133 51580792594 = iter 133 464227133345 := by
  decide +kernel
/-- Cell 17 at j = 683: u = 224419 + 683*262144 = 179268771, B = 103258812178, arrivals 105/184. -/
theorem cell17_arrivals :
    iter 105 103258812178 = 1 ∧ iter 184 929329309601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103258812178 ↔ P 929329309601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 103258812178 ≠ iter k 929329309601 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 683: u = 93347 + 683*524288 = 358182051, B = 206312861458, arrivals 106/136. -/
theorem cell18_arrivals :
    iter 106 206312861458 = 1 ∧ iter 136 1856815753121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206312861458 ↔ P 1856815753121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 2. -/
theorem cell18_meet : iter 135 206312861458 = iter 135 1856815753121 := by
  decide +kernel
/-- Cell 28 at j = 683: u = 409824419 + 683*452984832 = 309798464675, B = 178443915652882, arrivals 260/241. -/
theorem cell28_arrivals :
    iter 260 178443915652882 = 1 ∧ iter 241 1605995240875937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178443915652882 ↔ P 1605995240875937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 178443915652882 ≠ iter k 1605995240875937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 683: [0, 3, 5, 9, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 786898 ≠ iter k 7082081 ∧
    iter k 6300946 ≠ iter k 56708513 ∧
    iter k 25179922 ≠ iter k 226619297 ∧
    iter k 403238674 ≠ iter k 3629148065 ∧
    iter k 805793554 ≠ iter k 7252141985 ∧
    iter k 103258812178 ≠ iter k 929329309601 ∧
    iter k 178443915652882 ≠ iter k 1605995240875937 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ683

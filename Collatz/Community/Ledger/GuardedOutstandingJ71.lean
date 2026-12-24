set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 71.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 71, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 71 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 71.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ71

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










/-- Cell 0 at j = 71: u = 0 + 71*2 = 142, B = 81874, arrivals 118/91. -/
theorem cell0_arrivals :
    iter 118 81874 = 1 ∧ iter 91 736865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81874 ↔ P 736865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 81874 ≠ iter k 736865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 71: u = 1 + 71*4 = 285, B = 164242, arrivals 43/138. -/
theorem cell1_arrivals :
    iter 43 164242 = 1 ∧ iter 138 1478177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164242 ↔ P 1478177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 164242 ≠ iter k 1478177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 71: u = 7 + 71*8 = 575, B = 331282, arrivals 147/139. -/
theorem cell2_arrivals :
    iter 147 331282 = 1 ∧ iter 139 2981537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331282 ↔ P 2981537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 331282 = iter 146 2981537 := by
  decide +kernel
/-- Cell 3 at j = 71: u = 11 + 71*16 = 1147, B = 660754, arrivals 48/140. -/
theorem cell3_arrivals :
    iter 48 660754 = 1 ∧ iter 140 5946785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660754 ↔ P 5946785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 139, value 2. -/
theorem cell3_meet : iter 139 660754 = iter 139 5946785 := by
  decide +kernel
/-- Cell 4 at j = 71: u = 19 + 71*32 = 2291, B = 1319698, arrivals 111/114. -/
theorem cell4_arrivals :
    iter 111 1319698 = 1 ∧ iter 114 11877281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1319698 ↔ P 11877281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1319698 ≠ iter k 11877281 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 71: u = 3 + 71*64 = 4547, B = 2619154, arrivals 85/58. -/
theorem cell5_arrivals :
    iter 85 2619154 = 1 ∧ iter 58 23572385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2619154 ↔ P 23572385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 2619154 ≠ iter k 23572385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 71: u = 99 + 71*128 = 9187, B = 5291794, arrivals 116/97. -/
theorem cell6_arrivals :
    iter 116 5291794 = 1 ∧ iter 97 47626145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5291794 ↔ P 47626145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 5291794 ≠ iter k 47626145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 71: u = 35 + 71*256 = 18211, B = 10489618, arrivals 133/79. -/
theorem cell7_arrivals :
    iter 133 10489618 = 1 ∧ iter 79 94406561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10489618 ↔ P 94406561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 132, value 2. -/
theorem cell7_meet : iter 132 10489618 = iter 132 94406561 := by
  decide +kernel
/-- Cell 8 at j = 71: u = 419 + 71*512 = 36771, B = 21180178, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 21180178 = 1 ∧ iter 88 190621601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21180178 ↔ P 190621601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 58, value 1682. -/
theorem cell8_meet : iter 58 21180178 = iter 58 190621601 := by
  decide +kernel
/-- Cell 9 at j = 71: u = 675 + 71*1024 = 73379, B = 42266386, arrivals 127/173. -/
theorem cell9_arrivals :
    iter 127 42266386 = 1 ∧ iter 173 380397473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42266386 ↔ P 380397473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 172, value 2. -/
theorem cell9_meet : iter 172 42266386 = iter 172 380397473 := by
  decide +kernel
/-- Cell 10 at j = 71: u = 163 + 71*2048 = 145571, B = 83848978, arrivals 101/204. -/
theorem cell10_arrivals :
    iter 101 83848978 = 1 ∧ iter 204 754640801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83848978 ↔ P 754640801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 83848978 ≠ iter k 754640801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 71: u = 1187 + 71*4096 = 292003, B = 168193810, arrivals 129/240. -/
theorem cell11_arrivals :
    iter 129 168193810 = 1 ∧ iter 240 1513744289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168193810 ↔ P 1513744289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 168193810 ≠ iter k 1513744289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 71: u = 7331 + 71*8192 = 588963, B = 339242770, arrivals 103/203. -/
theorem cell12_arrivals :
    iter 103 339242770 = 1 ∧ iter 203 3053184929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339242770 ↔ P 3053184929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 202, value 2. -/
theorem cell12_meet : iter 202 339242770 = iter 202 3053184929 := by
  decide +kernel
/-- Cell 13 at j = 71: u = 3235 + 71*16384 = 1166499, B = 671903506, arrivals 207/107. -/
theorem cell13_arrivals :
    iter 207 671903506 = 1 ∧ iter 107 6047131553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671903506 ↔ P 6047131553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 671903506 = iter 206 6047131553 := by
  decide +kernel
/-- Cell 14 at j = 71: u = 11427 + 71*32768 = 2337955, B = 1346662162, arrivals 124/140. -/
theorem cell14_arrivals :
    iter 124 1346662162 = 1 ∧ iter 140 12119959457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1346662162 ↔ P 12119959457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 2. -/
theorem cell14_meet : iter 139 1346662162 = iter 139 12119959457 := by
  decide +kernel
/-- Cell 16 at j = 71: u = 27811 + 71*131072 = 9333923, B = 5376339730, arrivals 153/110. -/
theorem cell16_arrivals :
    iter 153 5376339730 = 1 ∧ iter 110 48387057569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5376339730 ↔ P 48387057569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 5376339730 ≠ iter k 48387057569 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 71: u = 224419 + 71*262144 = 18836643, B = 10849906450, arrivals 100/173. -/
theorem cell17_arrivals :
    iter 100 10849906450 = 1 ∧ iter 173 97649158049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10849906450 ↔ P 97649158049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 10849906450 ≠ iter k 97649158049 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 71: u = 93347 + 71*524288 = 37317795, B = 21495050002, arrivals 174/90. -/
theorem cell18_arrivals :
    iter 174 21495050002 = 1 ∧ iter 90 193455450017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21495050002 ↔ P 193455450017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 21495050002 = iter 173 193455450017 := by
  decide +kernel
/-- Cell 28 at j = 71: u = 409824419 + 71*452984832 = 32571747491, B = 18761326554898, arrivals 179/168. -/
theorem cell28_arrivals :
    iter 179 18761326554898 = 1 ∧ iter 168 168851938994081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18761326554898 ↔ P 168851938994081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 18761326554898 ≠ iter k 168851938994081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 71: [0, 1, 4, 5, 6, 10, 11, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 81874 ≠ iter k 736865 ∧
    iter k 164242 ≠ iter k 1478177 ∧
    iter k 1319698 ≠ iter k 11877281 ∧
    iter k 2619154 ≠ iter k 23572385 ∧
    iter k 5291794 ≠ iter k 47626145 ∧
    iter k 83848978 ≠ iter k 754640801 ∧
    iter k 168193810 ≠ iter k 1513744289 ∧
    iter k 5376339730 ≠ iter k 48387057569 ∧
    iter k 10849906450 ≠ iter k 97649158049 ∧
    iter k 18761326554898 ≠ iter k 168851938994081 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ71

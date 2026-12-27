set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1656.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1656, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1656 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1656.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1656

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










/-- Cell 0 at j = 1656: u = 0 + 1656*2 = 3312, B = 1907794, arrivals 102/83. -/
theorem cell0_arrivals :
    iter 102 1907794 = 1 ∧ iter 83 17170145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1907794 ↔ P 17170145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1907794 ≠ iter k 17170145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1656: u = 1 + 1656*4 = 6625, B = 3816082, arrivals 87/114. -/
theorem cell1_arrivals :
    iter 87 3816082 = 1 ∧ iter 114 34344737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3816082 ↔ P 34344737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3816082 ≠ iter k 34344737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1656: u = 7 + 1656*8 = 13255, B = 7634962, arrivals 88/107. -/
theorem cell2_arrivals :
    iter 88 7634962 = 1 ∧ iter 107 68714657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7634962 ↔ P 68714657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7634962 ≠ iter k 68714657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1656: u = 11 + 1656*16 = 26507, B = 15268114, arrivals 162/105. -/
theorem cell3_arrivals :
    iter 162 15268114 = 1 ∧ iter 105 137413025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15268114 ↔ P 137413025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15268114 ≠ iter k 137413025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1656: u = 19 + 1656*32 = 53011, B = 30534418, arrivals 201/90. -/
theorem cell4_arrivals :
    iter 201 30534418 = 1 ∧ iter 90 274809761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30534418 ↔ P 274809761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30534418 ≠ iter k 274809761 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1656: u = 3 + 1656*64 = 105987, B = 61048594, arrivals 107/164. -/
theorem cell5_arrivals :
    iter 107 61048594 = 1 ∧ iter 164 549437345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61048594 ↔ P 549437345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 61048594 ≠ iter k 549437345 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1656: u = 99 + 1656*128 = 212067, B = 122150674, arrivals 165/138. -/
theorem cell6_arrivals :
    iter 165 122150674 = 1 ∧ iter 138 1099356065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122150674 ↔ P 1099356065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 122150674 ≠ iter k 1099356065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1656: u = 35 + 1656*256 = 423971, B = 244207378, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 244207378 = 1 ∧ iter 109 2197866401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244207378 ↔ P 2197866401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24448313. -/
theorem cell7_meet : iter 16 244207378 = iter 16 2197866401 := by
  decide +kernel
/-- Cell 8 at j = 1656: u = 419 + 1656*512 = 848291, B = 488615698, arrivals 121/121. -/
theorem cell8_arrivals :
    iter 121 488615698 = 1 ∧ iter 121 4397541281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488615698 ↔ P 4397541281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 36687557. -/
theorem cell8_meet : iter 18 488615698 = iter 18 4397541281 := by
  decide +kernel
/-- Cell 9 at j = 1656: u = 675 + 1656*1024 = 1696419, B = 977137426, arrivals 168/214. -/
theorem cell9_arrivals :
    iter 168 977137426 = 1 ∧ iter 214 8794236833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977137426 ↔ P 8794236833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 213, value 2. -/
theorem cell9_meet : iter 213 977137426 = iter 213 8794236833 := by
  decide +kernel
/-- Cell 10 at j = 1656: u = 163 + 1656*2048 = 3391651, B = 1953591058, arrivals 96/161. -/
theorem cell10_arrivals :
    iter 96 1953591058 = 1 ∧ iter 161 17582319521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1953591058 ↔ P 17582319521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1953591058 ≠ iter k 17582319521 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1656: u = 1187 + 1656*4096 = 6784163, B = 3907677970, arrivals 113/151. -/
theorem cell11_arrivals :
    iter 113 3907677970 = 1 ∧ iter 151 35169101729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3907677970 ↔ P 35169101729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 3907677970 = iter 150 35169101729 := by
  decide +kernel
/-- Cell 12 at j = 1656: u = 7331 + 1656*8192 = 13573283, B = 7818211090, arrivals 152/179. -/
theorem cell12_arrivals :
    iter 152 7818211090 = 1 ∧ iter 179 70363899809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7818211090 ↔ P 70363899809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7818211090 ≠ iter k 70363899809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1656: u = 3235 + 1656*16384 = 27135139, B = 15629840146, arrivals 164/237. -/
theorem cell13_arrivals :
    iter 164 15629840146 = 1 ∧ iter 237 140668561313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15629840146 ↔ P 140668561313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15629840146 ≠ iter k 140668561313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1656: u = 11427 + 1656*32768 = 54275235, B = 31262535442, arrivals 119/119. -/
theorem cell14_arrivals :
    iter 119 31262535442 = 1 ∧ iter 119 281362818977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31262535442 ↔ P 281362818977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 122534. -/
theorem cell14_meet : iter 56 31262535442 = iter 56 281362818977 := by
  decide +kernel
/-- Cell 16 at j = 1656: u = 27811 + 1656*131072 = 217083043, B = 125039832850, arrivals 167/167. -/
theorem cell16_arrivals :
    iter 167 125039832850 = 1 ∧ iter 167 1125358495649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125039832850 ↔ P 1125358495649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 37174484. -/
theorem cell16_meet : iter 45 125039832850 = iter 45 1125358495649 := by
  decide +kernel
/-- Cell 17 at j = 1656: u = 224419 + 1656*262144 = 434334883, B = 250176892690, arrivals 122/157. -/
theorem cell17_arrivals :
    iter 122 250176892690 = 1 ∧ iter 157 2251592034209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250176892690 ↔ P 2251592034209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 250176892690 ≠ iter k 2251592034209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1656: u = 93347 + 1656*524288 = 868314275, B = 500149022482, arrivals 112/215. -/
theorem cell18_arrivals :
    iter 112 500149022482 = 1 ∧ iter 215 4501341202337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500149022482 ↔ P 4501341202337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 500149022482 ≠ iter k 4501341202337 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1656: u = 409824419 + 1656*452984832 = 750552706211, B = 432318358777618, arrivals 220/201. -/
theorem cell28_arrivals :
    iter 220 432318358777618 = 1 ∧ iter 201 3890865228998561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432318358777618 ↔ P 3890865228998561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 432318358777618 ≠ iter k 3890865228998561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 1656: [0, 1, 2, 3, 4, 5, 6, 10, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1907794 ≠ iter k 17170145 ∧
    iter k 3816082 ≠ iter k 34344737 ∧
    iter k 7634962 ≠ iter k 68714657 ∧
    iter k 15268114 ≠ iter k 137413025 ∧
    iter k 30534418 ≠ iter k 274809761 ∧
    iter k 61048594 ≠ iter k 549437345 ∧
    iter k 122150674 ≠ iter k 1099356065 ∧
    iter k 1953591058 ≠ iter k 17582319521 ∧
    iter k 7818211090 ≠ iter k 70363899809 ∧
    iter k 15629840146 ≠ iter k 140668561313 ∧
    iter k 250176892690 ≠ iter k 2251592034209 ∧
    iter k 500149022482 ≠ iter k 4501341202337 ∧
    iter k 432318358777618 ≠ iter k 3890865228998561 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1656

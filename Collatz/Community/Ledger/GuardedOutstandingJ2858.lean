set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2858.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2858, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2858 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2858.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2858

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










/-- Cell 0 at j = 2858: u = 0 + 2858*2 = 5716, B = 3292498, arrivals 79/109. -/
theorem cell0_arrivals :
    iter 79 3292498 = 1 ∧ iter 109 29632481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3292498 ↔ P 29632481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 3292498 = iter 108 29632481 := by
  decide +kernel
/-- Cell 1 at j = 2858: u = 1 + 2858*4 = 11433, B = 6585490, arrivals 213/64. -/
theorem cell1_arrivals :
    iter 213 6585490 = 1 ∧ iter 64 59269409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6585490 ↔ P 59269409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6585490 ≠ iter k 59269409 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2858: u = 7 + 2858*8 = 22871, B = 13173778, arrivals 84/100. -/
theorem cell2_arrivals :
    iter 84 13173778 = 1 ∧ iter 100 118564001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13173778 ↔ P 118564001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 13173778 = iter 99 118564001 := by
  decide +kernel
/-- Cell 3 at j = 2858: u = 11 + 2858*16 = 45739, B = 26345746, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 26345746 = 1 ∧ iter 101 237111713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26345746 ↔ P 237111713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 55, value 50186. -/
theorem cell3_meet : iter 55 26345746 = iter 55 237111713 := by
  decide +kernel
/-- Cell 4 at j = 2858: u = 19 + 2858*32 = 91475, B = 52689682, arrivals 86/224. -/
theorem cell4_arrivals :
    iter 86 52689682 = 1 ∧ iter 224 474207137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52689682 ↔ P 474207137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 223, value 2. -/
theorem cell4_meet : iter 223 52689682 = iter 223 474207137 := by
  decide +kernel
/-- Cell 5 at j = 2858: u = 3 + 2858*64 = 182915, B = 105359122, arrivals 84/117. -/
theorem cell5_arrivals :
    iter 84 105359122 = 1 ∧ iter 117 948232097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105359122 ↔ P 948232097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 105359122 ≠ iter k 948232097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2858: u = 99 + 2858*128 = 365923, B = 210771730, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 210771730 = 1 ∧ iter 123 1896945569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210771730 ↔ P 1896945569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 17803946. -/
theorem cell6_meet : iter 21 210771730 = iter 21 1896945569 := by
  decide +kernel
/-- Cell 7 at j = 2858: u = 35 + 2858*256 = 731683, B = 421449490, arrivals 151/86. -/
theorem cell7_arrivals :
    iter 151 421449490 = 1 ∧ iter 86 3793045409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421449490 ↔ P 3793045409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 421449490 ≠ iter k 3793045409 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2858: u = 419 + 2858*512 = 1463715, B = 843099922, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 843099922 = 1 ∧ iter 106 7587899297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843099922 ↔ P 7587899297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 213650642. -/
theorem cell8_meet : iter 21 843099922 = iter 21 7587899297 := by
  decide +kernel
/-- Cell 9 at j = 2858: u = 675 + 2858*1024 = 2927267, B = 1686105874, arrivals 164/121. -/
theorem cell9_arrivals :
    iter 164 1686105874 = 1 ∧ iter 121 15174952865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1686105874 ↔ P 15174952865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1686105874 ≠ iter k 15174952865 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2858: u = 163 + 2858*2048 = 5853347, B = 3371527954, arrivals 122/108. -/
theorem cell10_arrivals :
    iter 122 3371527954 = 1 ∧ iter 108 30343751585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3371527954 ↔ P 30343751585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 121, value 2. -/
theorem cell10_meet : iter 121 3371527954 = iter 121 30343751585 := by
  decide +kernel
/-- Cell 11 at j = 2858: u = 1187 + 2858*4096 = 11707555, B = 6743551762, arrivals 155/123. -/
theorem cell11_arrivals :
    iter 155 6743551762 = 1 ∧ iter 123 60691965857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6743551762 ↔ P 60691965857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 6743551762 = iter 154 60691965857 := by
  decide +kernel
/-- Cell 12 at j = 2858: u = 7331 + 2858*8192 = 23420067, B = 13489958674, arrivals 148/140. -/
theorem cell12_arrivals :
    iter 148 13489958674 = 1 ∧ iter 140 121409628065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13489958674 ↔ P 121409628065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 13489958674 = iter 147 121409628065 := by
  decide +kernel
/-- Cell 13 at j = 2858: u = 3235 + 2858*16384 = 46828707, B = 26973335314, arrivals 141/141. -/
theorem cell13_arrivals :
    iter 141 26973335314 = 1 ∧ iter 141 242760017825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26973335314 ↔ P 242760017825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 54129620. -/
theorem cell13_meet : iter 47 26973335314 = iter 47 242760017825 := by
  decide +kernel
/-- Cell 14 at j = 2858: u = 11427 + 2858*32768 = 93662371, B = 53949525778, arrivals 126/126. -/
theorem cell14_arrivals :
    iter 126 53949525778 = 1 ∧ iter 126 485545732001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53949525778 ↔ P 485545732001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 571574. -/
theorem cell14_meet : iter 72 53949525778 = iter 72 485545732001 := by
  decide +kernel
/-- Cell 16 at j = 2858: u = 27811 + 2858*131072 = 374631587, B = 215787794194, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 215787794194 = 1 ∧ iter 171 1942090147745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215787794194 ↔ P 1942090147745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 69, value 75269. -/
theorem cell16_meet : iter 69 215787794194 = iter 69 1942090147745 := by
  decide +kernel
/-- Cell 17 at j = 2858: u = 224419 + 2858*262144 = 749431971, B = 431672815378, arrivals 153/129. -/
theorem cell17_arrivals :
    iter 153 431672815378 = 1 ∧ iter 129 3885055338401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431672815378 ↔ P 3885055338401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 431672815378 = iter 152 3885055338401 := by
  decide +kernel
/-- Cell 18 at j = 2858: u = 93347 + 2858*524288 = 1498508451, B = 863140867858, arrivals 130/303. -/
theorem cell18_arrivals :
    iter 130 863140867858 = 1 ∧ iter 303 7768267810721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863140867858 ↔ P 7768267810721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 863140867858 ≠ iter k 7768267810721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2858: u = 409824419 + 2858*452984832 = 1295040474275, B = 745943313182482, arrivals 135/354. -/
theorem cell28_arrivals :
    iter 135 745943313182482 = 1 ∧ iter 354 6713489818642337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745943313182482 ↔ P 6713489818642337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 745943313182482 ≠ iter k 6713489818642337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2858: [1, 5, 7, 9, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6585490 ≠ iter k 59269409 ∧
    iter k 105359122 ≠ iter k 948232097 ∧
    iter k 421449490 ≠ iter k 3793045409 ∧
    iter k 1686105874 ≠ iter k 15174952865 ∧
    iter k 863140867858 ≠ iter k 7768267810721 ∧
    iter k 745943313182482 ≠ iter k 6713489818642337 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2858

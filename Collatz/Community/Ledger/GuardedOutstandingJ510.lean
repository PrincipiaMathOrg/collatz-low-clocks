set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 510.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 510, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 510 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 510.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ510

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










/-- Cell 0 at j = 510: u = 0 + 510*2 = 1020, B = 587602, arrivals 124/132. -/
theorem cell0_arrivals :
    iter 124 587602 = 1 ∧ iter 132 5288417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587602 ↔ P 5288417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 131, value 2. -/
theorem cell0_meet : iter 131 587602 = iter 131 5288417 := by
  decide +kernel
/-- Cell 1 at j = 510: u = 1 + 510*4 = 2041, B = 1175698, arrivals 106/209. -/
theorem cell1_arrivals :
    iter 106 1175698 = 1 ∧ iter 209 10581281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175698 ↔ P 10581281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1175698 ≠ iter k 10581281 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 510: u = 7 + 510*8 = 4087, B = 2354194, arrivals 107/102. -/
theorem cell2_arrivals :
    iter 107 2354194 = 1 ∧ iter 102 21187745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2354194 ↔ P 21187745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2354194 ≠ iter k 21187745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 510: u = 11 + 510*16 = 8171, B = 4706578, arrivals 192/116. -/
theorem cell3_arrivals :
    iter 192 4706578 = 1 ∧ iter 116 42359201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4706578 ↔ P 42359201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 191, value 2. -/
theorem cell3_meet : iter 191 4706578 = iter 191 42359201 := by
  decide +kernel
/-- Cell 4 at j = 510: u = 19 + 510*32 = 16339, B = 9411346, arrivals 128/128. -/
theorem cell4_arrivals :
    iter 128 9411346 = 1 ∧ iter 128 84702113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9411346 ↔ P 84702113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 149060. -/
theorem cell4_meet : iter 25 9411346 = iter 25 84702113 := by
  decide +kernel
/-- Cell 5 at j = 510: u = 3 + 510*64 = 32643, B = 18802450, arrivals 118/91. -/
theorem cell5_arrivals :
    iter 118 18802450 = 1 ∧ iter 91 169222049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18802450 ↔ P 169222049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 18802450 ≠ iter k 169222049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 510: u = 99 + 510*128 = 65379, B = 37658386, arrivals 168/168. -/
theorem cell6_arrivals :
    iter 168 37658386 = 1 ∧ iter 168 338925473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37658386 ↔ P 338925473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 56, value 107603. -/
theorem cell6_meet : iter 56 37658386 = iter 56 338925473 := by
  decide +kernel
/-- Cell 7 at j = 510: u = 35 + 510*256 = 130595, B = 75222802, arrivals 150/104. -/
theorem cell7_arrivals :
    iter 150 75222802 = 1 ∧ iter 104 677005217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75222802 ↔ P 677005217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 149, value 2. -/
theorem cell7_meet : iter 149 75222802 = iter 149 677005217 := by
  decide +kernel
/-- Cell 8 at j = 510: u = 419 + 510*512 = 261539, B = 150646546, arrivals 170/170. -/
theorem cell8_arrivals :
    iter 170 150646546 = 1 ∧ iter 170 1355818913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150646546 ↔ P 1355818913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 16966874. -/
theorem cell8_meet : iter 19 150646546 = iter 19 1355818913 := by
  decide +kernel
/-- Cell 9 at j = 510: u = 675 + 510*1024 = 522915, B = 301199122, arrivals 95/125. -/
theorem cell9_arrivals :
    iter 95 301199122 = 1 ∧ iter 125 2710792097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301199122 ↔ P 2710792097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 124, value 2. -/
theorem cell9_meet : iter 124 301199122 = iter 124 2710792097 := by
  decide +kernel
/-- Cell 10 at j = 510: u = 163 + 510*2048 = 1044643, B = 601714450, arrivals 96/180. -/
theorem cell10_arrivals :
    iter 96 601714450 = 1 ∧ iter 180 5415430049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601714450 ↔ P 5415430049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 601714450 = iter 179 5415430049 := by
  decide +kernel
/-- Cell 11 at j = 510: u = 1187 + 510*4096 = 2090147, B = 1203924754, arrivals 97/219. -/
theorem cell11_arrivals :
    iter 97 1203924754 = 1 ∧ iter 219 10835322785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1203924754 ↔ P 10835322785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 218, value 2. -/
theorem cell11_meet : iter 218 1203924754 = iter 218 10835322785 := by
  decide +kernel
/-- Cell 12 at j = 510: u = 7331 + 510*8192 = 4185251, B = 2410704658, arrivals 109/201. -/
theorem cell12_arrivals :
    iter 109 2410704658 = 1 ∧ iter 201 21696341921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2410704658 ↔ P 21696341921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 200, value 2. -/
theorem cell12_meet : iter 200 2410704658 = iter 200 21696341921 := by
  decide +kernel
/-- Cell 13 at j = 510: u = 3235 + 510*16384 = 8359075, B = 4814827282, arrivals 126/126. -/
theorem cell13_arrivals :
    iter 126 4814827282 = 1 ∧ iter 126 43333445537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4814827282 ↔ P 43333445537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 11451629. -/
theorem cell13_meet : iter 42 4814827282 = iter 42 43333445537 := by
  decide +kernel
/-- Cell 14 at j = 510: u = 11427 + 510*32768 = 16723107, B = 9632509714, arrivals 114/249. -/
theorem cell14_arrivals :
    iter 114 9632509714 = 1 ∧ iter 249 86692587425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9632509714 ↔ P 86692587425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9632509714 ≠ iter k 86692587425 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 510: u = 27811 + 510*131072 = 66874531, B = 38519729938, arrivals 186/186. -/
theorem cell16_arrivals :
    iter 186 38519729938 = 1 ∧ iter 186 346677569441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38519729938 ↔ P 346677569441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 132, value 17711. -/
theorem cell16_meet : iter 132 38519729938 = iter 132 346677569441 := by
  decide +kernel
/-- Cell 17 at j = 510: u = 224419 + 510*262144 = 133917859, B = 77136686866, arrivals 160/198. -/
theorem cell17_arrivals :
    iter 160 77136686866 = 1 ∧ iter 198 694230181793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77136686866 ↔ P 694230181793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 77136686866 = iter 197 694230181793 := by
  decide +kernel
/-- Cell 18 at j = 510: u = 93347 + 510*524288 = 267480227, B = 154068610834, arrivals 104/207. -/
theorem cell18_arrivals :
    iter 104 154068610834 = 1 ∧ iter 207 1386617497505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154068610834 ↔ P 1386617497505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 154068610834 ≠ iter k 1386617497505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 510: u = 409824419 + 510*452984832 = 231432088739, B = 133304883113746, arrivals 185/296. -/
theorem cell28_arrivals :
    iter 185 133304883113746 = 1 ∧ iter 296 1199743948023713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133304883113746 ↔ P 1199743948023713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 133304883113746 ≠ iter k 1199743948023713 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 510: [1, 2, 5, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1175698 ≠ iter k 10581281 ∧
    iter k 2354194 ≠ iter k 21187745 ∧
    iter k 18802450 ≠ iter k 169222049 ∧
    iter k 9632509714 ≠ iter k 86692587425 ∧
    iter k 154068610834 ≠ iter k 1386617497505 ∧
    iter k 133304883113746 ≠ iter k 1199743948023713 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ510

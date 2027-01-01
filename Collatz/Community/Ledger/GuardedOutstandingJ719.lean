set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 719.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 719, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 719 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 719.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ719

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










/-- Cell 0 at j = 719: u = 0 + 719*2 = 1438, B = 828370, arrivals 115/123. -/
theorem cell0_arrivals :
    iter 115 828370 = 1 ∧ iter 123 7455329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828370 ↔ P 7455329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 828370 = iter 122 7455329 := by
  decide +kernel
/-- Cell 1 at j = 719: u = 1 + 719*4 = 2877, B = 1657234, arrivals 78/97. -/
theorem cell1_arrivals :
    iter 78 1657234 = 1 ∧ iter 97 14915105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1657234 ↔ P 14915105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1657234 ≠ iter k 14915105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 719: u = 7 + 719*8 = 5759, B = 3317266, arrivals 79/182. -/
theorem cell2_arrivals :
    iter 79 3317266 = 1 ∧ iter 182 29855393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3317266 ↔ P 29855393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3317266 ≠ iter k 29855393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 719: u = 11 + 719*16 = 11515, B = 6632722, arrivals 126/118. -/
theorem cell3_arrivals :
    iter 126 6632722 = 1 ∧ iter 118 59694497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6632722 ↔ P 59694497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 6632722 = iter 125 59694497 := by
  decide +kernel
/-- Cell 4 at j = 719: u = 19 + 719*32 = 23027, B = 13263634, arrivals 100/100. -/
theorem cell4_arrivals :
    iter 100 13263634 = 1 ∧ iter 100 119372705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13263634 ↔ P 119372705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 71, value 2531. -/
theorem cell4_meet : iter 71 13263634 = iter 71 119372705 := by
  decide +kernel
/-- Cell 5 at j = 719: u = 3 + 719*64 = 46019, B = 26507026, arrivals 131/101. -/
theorem cell5_arrivals :
    iter 131 26507026 = 1 ∧ iter 101 238563233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26507026 ↔ P 238563233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 130, value 2. -/
theorem cell5_meet : iter 130 26507026 = iter 130 238563233 := by
  decide +kernel
/-- Cell 6 at j = 719: u = 99 + 719*128 = 92131, B = 53067538, arrivals 132/83. -/
theorem cell6_arrivals :
    iter 132 53067538 = 1 ∧ iter 83 477607841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53067538 ↔ P 477607841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 53067538 ≠ iter k 477607841 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 719: u = 35 + 719*256 = 184099, B = 106041106, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 106041106 = 1 ∧ iter 141 954369953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106041106 ↔ P 954369953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 23886191. -/
theorem cell7_meet : iter 18 106041106 = iter 18 954369953 := by
  decide +kernel
/-- Cell 8 at j = 719: u = 419 + 719*512 = 368547, B = 212283154, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 212283154 = 1 ∧ iter 142 1910548385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212283154 ↔ P 1910548385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 37, value 1795187. -/
theorem cell8_meet : iter 37 212283154 = iter 37 1910548385 := by
  decide +kernel
/-- Cell 9 at j = 719: u = 675 + 719*1024 = 736931, B = 424472338, arrivals 105/170. -/
theorem cell9_arrivals :
    iter 105 424472338 = 1 ∧ iter 170 3820251041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424472338 ↔ P 3820251041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 424472338 ≠ iter k 3820251041 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 719: u = 163 + 719*2048 = 1472675, B = 848260882, arrivals 117/201. -/
theorem cell10_arrivals :
    iter 117 848260882 = 1 ∧ iter 201 7634347937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848260882 ↔ P 7634347937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 200, value 2. -/
theorem cell10_meet : iter 200 848260882 = iter 200 7634347937 := by
  decide +kernel
/-- Cell 11 at j = 719: u = 1187 + 719*4096 = 2946211, B = 1697017618, arrivals 210/126. -/
theorem cell11_arrivals :
    iter 210 1697017618 = 1 ∧ iter 126 15273158561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1697017618 ↔ P 15273158561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 209, value 2. -/
theorem cell11_meet : iter 209 1697017618 = iter 209 15273158561 := by
  decide +kernel
/-- Cell 12 at j = 719: u = 7331 + 719*8192 = 5897379, B = 3396890386, arrivals 119/238. -/
theorem cell12_arrivals :
    iter 119 3396890386 = 1 ∧ iter 238 30572013473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3396890386 ↔ P 30572013473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3396890386 ≠ iter k 30572013473 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 719: u = 3235 + 719*16384 = 11783331, B = 6787198738, arrivals 193/128. -/
theorem cell13_arrivals :
    iter 193 6787198738 = 1 ∧ iter 128 61084788641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6787198738 ↔ P 61084788641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6787198738 ≠ iter k 61084788641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 719: u = 11427 + 719*32768 = 23571619, B = 13577252626, arrivals 129/140. -/
theorem cell14_arrivals :
    iter 129 13577252626 = 1 ∧ iter 140 122195273633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13577252626 ↔ P 122195273633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13577252626 ≠ iter k 122195273633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 719: u = 27811 + 719*131072 = 94268579, B = 54298701586, arrivals 93/131. -/
theorem cell16_arrivals :
    iter 93 54298701586 = 1 ∧ iter 131 488688314273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54298701586 ↔ P 488688314273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 130, value 2. -/
theorem cell16_meet : iter 130 54298701586 = iter 130 488688314273 := by
  decide +kernel
/-- Cell 17 at j = 719: u = 224419 + 719*262144 = 188705955, B = 108694630162, arrivals 178/178. -/
theorem cell17_arrivals :
    iter 178 108694630162 = 1 ∧ iter 178 978251671457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108694630162 ↔ P 978251671457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 111, value 65735. -/
theorem cell17_meet : iter 111 108694630162 = iter 111 978251671457 := by
  decide +kernel
/-- Cell 18 at j = 719: u = 93347 + 719*524288 = 377056419, B = 217184497426, arrivals 114/114. -/
theorem cell18_arrivals :
    iter 114 217184497426 = 1 ∧ iter 114 1954660476833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217184497426 ↔ P 1954660476833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 60, value 1436492. -/
theorem cell18_meet : iter 60 217184497426 = iter 60 1954660476833 := by
  decide +kernel
/-- Cell 28 at j = 719: u = 409824419 + 719*452984832 = 326105918627, B = 187837009129234, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 187837009129234 = 1 ∧ iter 222 1690533082163105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187837009129234 ↔ P 1690533082163105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 68, value 131032523. -/
theorem cell28_meet : iter 68 187837009129234 = iter 68 1690533082163105 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 719: [1, 2, 6, 9, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1657234 ≠ iter k 14915105 ∧
    iter k 3317266 ≠ iter k 29855393 ∧
    iter k 53067538 ≠ iter k 477607841 ∧
    iter k 424472338 ≠ iter k 3820251041 ∧
    iter k 3396890386 ≠ iter k 30572013473 ∧
    iter k 6787198738 ≠ iter k 61084788641 ∧
    iter k 13577252626 ≠ iter k 122195273633 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ719

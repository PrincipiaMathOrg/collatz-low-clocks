set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 245.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 245, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 245 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 245.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ245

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










/-- Cell 0 at j = 245: u = 0 + 245*2 = 490, B = 282322, arrivals 58/96. -/
theorem cell0_arrivals :
    iter 58 282322 = 1 ∧ iter 96 2540897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282322 ↔ P 2540897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 282322 = iter 95 2540897 := by
  decide +kernel
/-- Cell 1 at j = 245: u = 1 + 245*4 = 981, B = 565138, arrivals 89/105. -/
theorem cell1_arrivals :
    iter 89 565138 = 1 ∧ iter 105 5086241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565138 ↔ P 5086241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 565138 = iter 104 5086241 := by
  decide +kernel
/-- Cell 2 at j = 245: u = 7 + 245*8 = 1967, B = 1133074, arrivals 117/144. -/
theorem cell2_arrivals :
    iter 117 1133074 = 1 ∧ iter 144 10197665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1133074 ↔ P 10197665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1133074 ≠ iter k 10197665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 245: u = 11 + 245*16 = 3931, B = 2264338, arrivals 61/61. -/
theorem cell3_arrivals :
    iter 61 2264338 = 1 ∧ iter 61 20379041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2264338 ↔ P 20379041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 30260. -/
theorem cell3_meet : iter 30 2264338 = iter 30 20379041 := by
  decide +kernel
/-- Cell 4 at j = 245: u = 19 + 245*32 = 7859, B = 4526866, arrivals 89/62. -/
theorem cell4_arrivals :
    iter 89 4526866 = 1 ∧ iter 62 40741793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4526866 ↔ P 40741793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4526866 ≠ iter k 40741793 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 245: u = 3 + 245*64 = 15683, B = 9033490, arrivals 109/109. -/
theorem cell5_arrivals :
    iter 109 9033490 = 1 ∧ iter 109 81301409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9033490 ↔ P 81301409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 2575334. -/
theorem cell5_meet : iter 24 9033490 = iter 24 81301409 := by
  decide +kernel
/-- Cell 6 at j = 245: u = 99 + 245*128 = 31459, B = 18120466, arrivals 167/78. -/
theorem cell6_arrivals :
    iter 167 18120466 = 1 ∧ iter 78 163084193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18120466 ↔ P 163084193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 18120466 ≠ iter k 163084193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 245: u = 35 + 245*256 = 62755, B = 36146962, arrivals 130/111. -/
theorem cell7_arrivals :
    iter 130 36146962 = 1 ∧ iter 111 325322657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36146962 ↔ P 325322657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 36146962 ≠ iter k 325322657 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 245: u = 419 + 245*512 = 125859, B = 72494866, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 72494866 = 1 ∧ iter 104 652453793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72494866 ↔ P 652453793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 4592747. -/
theorem cell8_meet : iter 23 72494866 = iter 23 652453793 := by
  decide +kernel
/-- Cell 9 at j = 245: u = 675 + 245*1024 = 251555, B = 144895762, arrivals 151/97. -/
theorem cell9_arrivals :
    iter 151 144895762 = 1 ∧ iter 97 1304061857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144895762 ↔ P 1304061857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 144895762 = iter 150 1304061857 := by
  decide +kernel
/-- Cell 10 at j = 245: u = 163 + 245*2048 = 501923, B = 289107730, arrivals 179/198. -/
theorem cell10_arrivals :
    iter 179 289107730 = 1 ∧ iter 198 2601969569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289107730 ↔ P 2601969569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 289107730 ≠ iter k 2601969569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 245: u = 1187 + 245*4096 = 1004707, B = 578711314, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 578711314 = 1 ∧ iter 115 5208401825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578711314 ↔ P 5208401825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 68, value 10901. -/
theorem cell11_meet : iter 68 578711314 = iter 68 5208401825 := by
  decide +kernel
/-- Cell 12 at j = 245: u = 7331 + 245*8192 = 2014371, B = 1160277778, arrivals 257/257. -/
theorem cell12_arrivals :
    iter 257 1160277778 = 1 ∧ iter 257 10442500001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1160277778 ↔ P 10442500001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 70, value 3982826. -/
theorem cell12_meet : iter 70 1160277778 = iter 70 10442500001 := by
  decide +kernel
/-- Cell 13 at j = 245: u = 3235 + 245*16384 = 4017315, B = 2313973522, arrivals 155/101. -/
theorem cell13_arrivals :
    iter 155 2313973522 = 1 ∧ iter 101 20825761697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2313973522 ↔ P 20825761697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 2. -/
theorem cell13_meet : iter 154 2313973522 = iter 154 20825761697 := by
  decide +kernel
/-- Cell 14 at j = 245: u = 11427 + 245*32768 = 8039587, B = 4630802194, arrivals 156/213. -/
theorem cell14_arrivals :
    iter 156 4630802194 = 1 ∧ iter 213 41677219745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4630802194 ↔ P 41677219745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4630802194 ≠ iter k 41677219745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 245: u = 27811 + 245*131072 = 32140451, B = 18512899858, arrivals 104/158. -/
theorem cell16_arrivals :
    iter 104 18512899858 = 1 ∧ iter 158 166616098721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18512899858 ↔ P 166616098721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 157, value 2. -/
theorem cell16_meet : iter 157 18512899858 = iter 157 166616098721 := by
  decide +kernel
/-- Cell 17 at j = 245: u = 224419 + 245*262144 = 64449699, B = 37123026706, arrivals 132/140. -/
theorem cell17_arrivals :
    iter 132 37123026706 = 1 ∧ iter 140 334107240353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37123026706 ↔ P 334107240353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 139, value 2. -/
theorem cell17_meet : iter 139 37123026706 = iter 139 334107240353 := by
  decide +kernel
/-- Cell 18 at j = 245: u = 93347 + 245*524288 = 128543907, B = 74041290514, arrivals 160/217. -/
theorem cell18_arrivals :
    iter 160 74041290514 = 1 ∧ iter 217 666371614625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74041290514 ↔ P 666371614625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 74041290514 ≠ iter k 666371614625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 245: u = 409824419 + 245*452984832 = 111391108259, B = 64161278357266, arrivals 230/195. -/
theorem cell28_arrivals :
    iter 230 64161278357266 = 1 ∧ iter 195 577451505215393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64161278357266 ↔ P 577451505215393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 64161278357266 ≠ iter k 577451505215393 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 245: [2, 4, 6, 7, 10, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1133074 ≠ iter k 10197665 ∧
    iter k 4526866 ≠ iter k 40741793 ∧
    iter k 18120466 ≠ iter k 163084193 ∧
    iter k 36146962 ≠ iter k 325322657 ∧
    iter k 289107730 ≠ iter k 2601969569 ∧
    iter k 4630802194 ≠ iter k 41677219745 ∧
    iter k 74041290514 ≠ iter k 666371614625 ∧
    iter k 64161278357266 ≠ iter k 577451505215393 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ245

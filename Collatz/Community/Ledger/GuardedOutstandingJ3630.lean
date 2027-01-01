set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3630.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3630, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3630 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3630.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3630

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










/-- Cell 0 at j = 3630: u = 0 + 3630*2 = 7260, B = 4181842, arrivals 130/130. -/
theorem cell0_arrivals :
    iter 130 4181842 = 1 ∧ iter 130 37636577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4181842 ↔ P 37636577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 21, value 1059725. -/
theorem cell0_meet : iter 21 4181842 = iter 21 37636577 := by
  decide +kernel
/-- Cell 1 at j = 3630: u = 1 + 3630*4 = 14521, B = 8364178, arrivals 120/104. -/
theorem cell1_arrivals :
    iter 120 8364178 = 1 ∧ iter 104 75277601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8364178 ↔ P 75277601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8364178 = iter 119 75277601 := by
  decide +kernel
/-- Cell 2 at j = 3630: u = 7 + 3630*8 = 29047, B = 16731154, arrivals 94/197. -/
theorem cell2_arrivals :
    iter 94 16731154 = 1 ∧ iter 197 150580385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16731154 ↔ P 150580385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16731154 ≠ iter k 150580385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3630: u = 11 + 3630*16 = 58091, B = 33460498, arrivals 106/122. -/
theorem cell3_arrivals :
    iter 106 33460498 = 1 ∧ iter 122 301144481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33460498 ↔ P 301144481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 33460498 = iter 121 301144481 := by
  decide +kernel
/-- Cell 4 at j = 3630: u = 19 + 3630*32 = 116179, B = 66919186, arrivals 123/134. -/
theorem cell4_arrivals :
    iter 123 66919186 = 1 ∧ iter 134 602272673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66919186 ↔ P 602272673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66919186 ≠ iter k 602272673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3630: u = 3 + 3630*64 = 232323, B = 133818130, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 133818130 = 1 ∧ iter 97 1204363169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133818130 ↔ P 1204363169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 8477741. -/
theorem cell5_meet : iter 23 133818130 = iter 23 1204363169 := by
  decide +kernel
/-- Cell 6 at j = 3630: u = 99 + 3630*128 = 464739, B = 267689746, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 267689746 = 1 ∧ iter 155 2409207713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267689746 ↔ P 2409207713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 424451. -/
theorem cell6_meet : iter 41 267689746 = iter 41 2409207713 := by
  decide +kernel
/-- Cell 7 at j = 3630: u = 35 + 3630*256 = 929315, B = 535285522, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 535285522 = 1 ∧ iter 126 4817569697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535285522 ↔ P 4817569697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 84, value 1010. -/
theorem cell7_meet : iter 84 535285522 = iter 84 4817569697 := by
  decide +kernel
/-- Cell 8 at j = 3630: u = 419 + 3630*512 = 1858979, B = 1070771986, arrivals 203/203. -/
theorem cell8_arrivals :
    iter 203 1070771986 = 1 ∧ iter 203 9636947873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070771986 ↔ P 9636947873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 120597869. -/
theorem cell8_meet : iter 19 1070771986 = iter 19 9636947873 := by
  decide +kernel
/-- Cell 9 at j = 3630: u = 675 + 3630*1024 = 3717795, B = 2141450002, arrivals 128/147. -/
theorem cell9_arrivals :
    iter 128 2141450002 = 1 ∧ iter 147 19273050017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2141450002 ↔ P 19273050017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2141450002 ≠ iter k 19273050017 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3630: u = 163 + 3630*2048 = 7434403, B = 4282216210, arrivals 129/151. -/
theorem cell10_arrivals :
    iter 129 4282216210 = 1 ∧ iter 151 38539945889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4282216210 ↔ P 38539945889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 4282216210 = iter 150 38539945889 := by
  decide +kernel
/-- Cell 11 at j = 3630: u = 1187 + 3630*4096 = 14869667, B = 8564928274, arrivals 130/252. -/
theorem cell11_arrivals :
    iter 130 8564928274 = 1 ∧ iter 252 77084354465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8564928274 ↔ P 77084354465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 251, value 2. -/
theorem cell11_meet : iter 251 8564928274 = iter 251 77084354465 := by
  decide +kernel
/-- Cell 12 at j = 3630: u = 7331 + 3630*8192 = 29744291, B = 17132711698, arrivals 142/226. -/
theorem cell12_arrivals :
    iter 142 17132711698 = 1 ∧ iter 226 154194405281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17132711698 ↔ P 154194405281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 17132711698 = iter 225 154194405281 := by
  decide +kernel
/-- Cell 13 at j = 3630: u = 3235 + 3630*16384 = 59477155, B = 34258841362, arrivals 292/208. -/
theorem cell13_arrivals :
    iter 292 34258841362 = 1 ∧ iter 208 308329572257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34258841362 ↔ P 308329572257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 291, value 2. -/
theorem cell13_meet : iter 291 34258841362 = iter 291 308329572257 := by
  decide +kernel
/-- Cell 14 at j = 3630: u = 11427 + 3630*32768 = 118959267, B = 68520537874, arrivals 106/155. -/
theorem cell14_arrivals :
    iter 106 68520537874 = 1 ∧ iter 155 616684840865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68520537874 ↔ P 616684840865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68520537874 ≠ iter k 616684840865 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3630: u = 27811 + 3630*131072 = 475819171, B = 274071842578, arrivals 219/219. -/
theorem cell16_arrivals :
    iter 219 274071842578 = 1 ∧ iter 219 2466646583201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274071842578 ↔ P 2466646583201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 13765592. -/
theorem cell16_meet : iter 65 274071842578 = iter 65 2466646583201 := by
  decide +kernel
/-- Cell 17 at j = 3630: u = 224419 + 3630*262144 = 951807139, B = 548240912146, arrivals 147/296. -/
theorem cell17_arrivals :
    iter 147 548240912146 = 1 ∧ iter 296 4934168209313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548240912146 ↔ P 4934168209313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 548240912146 ≠ iter k 4934168209313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3630: u = 93347 + 3630*524288 = 1903258787, B = 1096277061394, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 1096277061394 = 1 ∧ iter 137 9866493552545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096277061394 ↔ P 9866493552545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 1044135731. -/
theorem cell18_meet : iter 56 1096277061394 = iter 56 9866493552545 := by
  decide +kernel
/-- Cell 28 at j = 3630: u = 409824419 + 3630*452984832 = 1644744764579, B = 947372984397586, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 947372984397586 = 1 ∧ iter 199 8526356859578273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947372984397586 ↔ P 8526356859578273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 181, value 101. -/
theorem cell28_meet : iter 181 947372984397586 = iter 181 8526356859578273 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3630: [2, 4, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16731154 ≠ iter k 150580385 ∧
    iter k 66919186 ≠ iter k 602272673 ∧
    iter k 2141450002 ≠ iter k 19273050017 ∧
    iter k 68520537874 ≠ iter k 616684840865 ∧
    iter k 548240912146 ≠ iter k 4934168209313 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3630

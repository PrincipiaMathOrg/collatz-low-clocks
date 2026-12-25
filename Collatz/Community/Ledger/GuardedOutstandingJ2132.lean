set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2132.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2132, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2132 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2132.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2132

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










/-- Cell 0 at j = 2132: u = 0 + 2132*2 = 4264, B = 2456146, arrivals 96/134. -/
theorem cell0_arrivals :
    iter 96 2456146 = 1 ∧ iter 134 22105313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2456146 ↔ P 22105313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 133, value 2. -/
theorem cell0_meet : iter 133 2456146 = iter 133 22105313 := by
  decide +kernel
/-- Cell 1 at j = 2132: u = 1 + 2132*4 = 8529, B = 4912786, arrivals 97/135. -/
theorem cell1_arrivals :
    iter 97 4912786 = 1 ∧ iter 135 44215073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4912786 ↔ P 44215073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 4912786 = iter 134 44215073 := by
  decide +kernel
/-- Cell 2 at j = 2132: u = 7 + 2132*8 = 17063, B = 9828370, arrivals 112/117. -/
theorem cell2_arrivals :
    iter 112 9828370 = 1 ∧ iter 117 88455329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9828370 ↔ P 88455329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9828370 ≠ iter k 88455329 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2132: u = 11 + 2132*16 = 34123, B = 19654930, arrivals 91/91. -/
theorem cell3_arrivals :
    iter 91 19654930 = 1 ∧ iter 91 176894369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19654930 ↔ P 176894369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 1867790. -/
theorem cell3_meet : iter 24 19654930 = iter 24 176894369 := by
  decide +kernel
/-- Cell 4 at j = 2132: u = 19 + 2132*32 = 68243, B = 39308050, arrivals 92/92. -/
theorem cell4_arrivals :
    iter 92 39308050 = 1 ∧ iter 92 353772449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39308050 ↔ P 353772449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 841448. -/
theorem cell4_meet : iter 42 39308050 = iter 42 353772449 := by
  decide +kernel
/-- Cell 5 at j = 2132: u = 3 + 2132*64 = 136451, B = 78595858, arrivals 199/185. -/
theorem cell5_arrivals :
    iter 199 78595858 = 1 ∧ iter 185 707362721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78595858 ↔ P 707362721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 198, value 2. -/
theorem cell5_meet : iter 198 78595858 = iter 198 707362721 := by
  decide +kernel
/-- Cell 6 at j = 2132: u = 99 + 2132*128 = 272995, B = 157245202, arrivals 94/94. -/
theorem cell6_arrivals :
    iter 94 157245202 = 1 ∧ iter 94 1415206817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157245202 ↔ P 1415206817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 67, value 5924. -/
theorem cell6_meet : iter 67 157245202 = iter 67 1415206817 := by
  decide +kernel
/-- Cell 7 at j = 2132: u = 35 + 2132*256 = 545827, B = 314396434, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 314396434 = 1 ∧ iter 141 2829567905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314396434 ↔ P 2829567905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31475144. -/
theorem cell7_meet : iter 16 314396434 = iter 16 2829567905 := by
  decide +kernel
/-- Cell 8 at j = 2132: u = 419 + 2132*512 = 1092003, B = 628993810, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 628993810 = 1 ∧ iter 96 5660944289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628993810 ↔ P 5660944289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 78, value 938. -/
theorem cell8_meet : iter 78 628993810 = iter 78 5660944289 := by
  decide +kernel
/-- Cell 9 at j = 2132: u = 675 + 2132*1024 = 2183843, B = 1257893650, arrivals 208/119. -/
theorem cell9_arrivals :
    iter 208 1257893650 = 1 ∧ iter 119 11321042849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1257893650 ↔ P 11321042849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1257893650 ≠ iter k 11321042849 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2132: u = 163 + 2132*2048 = 4366499, B = 2515103506, arrivals 98/125. -/
theorem cell10_arrivals :
    iter 98 2515103506 = 1 ∧ iter 125 22635931553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2515103506 ↔ P 22635931553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2515103506 ≠ iter k 22635931553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2132: u = 1187 + 2132*4096 = 8733859, B = 5030702866, arrivals 126/210. -/
theorem cell11_arrivals :
    iter 126 5030702866 = 1 ∧ iter 210 45276325793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5030702866 ↔ P 45276325793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 209, value 2. -/
theorem cell11_meet : iter 209 5030702866 = iter 209 45276325793 := by
  decide +kernel
/-- Cell 12 at j = 2132: u = 7331 + 2132*8192 = 17472675, B = 10064260882, arrivals 230/222. -/
theorem cell12_arrivals :
    iter 230 10064260882 = 1 ∧ iter 222 90578347937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10064260882 ↔ P 90578347937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 229, value 2. -/
theorem cell12_meet : iter 229 10064260882 = iter 229 90578347937 := by
  decide +kernel
/-- Cell 13 at j = 2132: u = 3235 + 2132*16384 = 34933923, B = 20121939730, arrivals 193/212. -/
theorem cell13_arrivals :
    iter 193 20121939730 = 1 ∧ iter 212 181097457569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20121939730 ↔ P 181097457569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20121939730 ≠ iter k 181097457569 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2132: u = 11427 + 2132*32768 = 69872803, B = 40246734610, arrivals 129/194. -/
theorem cell14_arrivals :
    iter 129 40246734610 = 1 ∧ iter 194 362220611489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40246734610 ↔ P 362220611489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40246734610 ≠ iter k 362220611489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2132: u = 27811 + 2132*131072 = 279473315, B = 160976629522, arrivals 150/207. -/
theorem cell16_arrivals :
    iter 150 160976629522 = 1 ∧ iter 207 1448789665697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160976629522 ↔ P 1448789665697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 160976629522 ≠ iter k 1448789665697 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2132: u = 224419 + 2132*262144 = 559115427, B = 322050486034, arrivals 235/235. -/
theorem cell17_arrivals :
    iter 235 322050486034 = 1 ∧ iter 235 2898454374305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322050486034 ↔ P 2898454374305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 114, value 17747759. -/
theorem cell17_meet : iter 114 322050486034 = iter 114 2898454374305 := by
  decide +kernel
/-- Cell 18 at j = 2132: u = 93347 + 2132*524288 = 1117875363, B = 643896209170, arrivals 190/217. -/
theorem cell18_arrivals :
    iter 190 643896209170 = 1 ∧ iter 217 5795065882529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643896209170 ↔ P 5795065882529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 643896209170 ≠ iter k 5795065882529 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2132: u = 409824419 + 2132*452984832 = 966173486243, B = 556515928076050, arrivals 260/260. -/
theorem cell28_arrivals :
    iter 260 556515928076050 = 1 ∧ iter 260 5008643352684449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556515928076050 ↔ P 5008643352684449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 93, value 4482375428. -/
theorem cell28_meet : iter 93 556515928076050 = iter 93 5008643352684449 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2132: [2, 9, 10, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9828370 ≠ iter k 88455329 ∧
    iter k 1257893650 ≠ iter k 11321042849 ∧
    iter k 2515103506 ≠ iter k 22635931553 ∧
    iter k 20121939730 ≠ iter k 181097457569 ∧
    iter k 40246734610 ≠ iter k 362220611489 ∧
    iter k 160976629522 ≠ iter k 1448789665697 ∧
    iter k 643896209170 ≠ iter k 5795065882529 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2132

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1670.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1670, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1670 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1670.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1670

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










/-- Cell 0 at j = 1670: u = 0 + 1670*2 = 3340, B = 1923922, arrivals 86/83. -/
theorem cell0_arrivals :
    iter 86 1923922 = 1 ∧ iter 83 17315297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1923922 ↔ P 17315297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1923922 ≠ iter k 17315297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1670: u = 1 + 1670*4 = 6681, B = 3848338, arrivals 136/52. -/
theorem cell1_arrivals :
    iter 136 3848338 = 1 ∧ iter 52 34635041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3848338 ↔ P 34635041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 3848338 = iter 135 34635041 := by
  decide +kernel
/-- Cell 2 at j = 1670: u = 7 + 1670*8 = 13367, B = 7699474, arrivals 115/169. -/
theorem cell2_arrivals :
    iter 115 7699474 = 1 ∧ iter 169 69295265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7699474 ↔ P 69295265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 7699474 = iter 168 69295265 := by
  decide +kernel
/-- Cell 3 at j = 1670: u = 11 + 1670*16 = 26731, B = 15397138, arrivals 105/124. -/
theorem cell3_arrivals :
    iter 105 15397138 = 1 ∧ iter 124 138574241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15397138 ↔ P 138574241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15397138 ≠ iter k 138574241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1670: u = 19 + 1670*32 = 53459, B = 30792466, arrivals 144/87. -/
theorem cell4_arrivals :
    iter 144 30792466 = 1 ∧ iter 87 277132193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30792466 ↔ P 277132193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30792466 ≠ iter k 277132193 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1670: u = 3 + 1670*64 = 106883, B = 61564690, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 61564690 = 1 ∧ iter 107 554082209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61564690 ↔ P 554082209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 91, value 74. -/
theorem cell5_meet : iter 91 61564690 = iter 91 554082209 := by
  decide +kernel
/-- Cell 6 at j = 1670: u = 99 + 1670*128 = 213859, B = 123182866, arrivals 138/230. -/
theorem cell6_arrivals :
    iter 138 123182866 = 1 ∧ iter 230 1108645793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123182866 ↔ P 1108645793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 229, value 2. -/
theorem cell6_meet : iter 229 123182866 = iter 229 1108645793 := by
  decide +kernel
/-- Cell 7 at j = 1670: u = 35 + 1670*256 = 427555, B = 246271762, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 246271762 = 1 ∧ iter 147 2216445857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246271762 ↔ P 2216445857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 30, value 365672. -/
theorem cell7_meet : iter 30 246271762 = iter 30 2216445857 := by
  decide +kernel
/-- Cell 8 at j = 1670: u = 419 + 1670*512 = 855459, B = 492744466, arrivals 148/148. -/
theorem cell8_arrivals :
    iter 148 492744466 = 1 ∧ iter 148 4434700193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492744466 ↔ P 4434700193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 60, value 3260. -/
theorem cell8_meet : iter 60 492744466 = iter 60 4434700193 := by
  decide +kernel
/-- Cell 9 at j = 1670: u = 675 + 1670*1024 = 1710755, B = 985394962, arrivals 149/111. -/
theorem cell9_arrivals :
    iter 149 985394962 = 1 ∧ iter 111 8868554657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985394962 ↔ P 8868554657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 985394962 = iter 148 8868554657 := by
  decide +kernel
/-- Cell 10 at j = 1670: u = 163 + 1670*2048 = 3420323, B = 1970106130, arrivals 112/177. -/
theorem cell10_arrivals :
    iter 112 1970106130 = 1 ∧ iter 177 17730955169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1970106130 ↔ P 17730955169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1970106130 ≠ iter k 17730955169 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1670: u = 1187 + 1670*4096 = 6841507, B = 3940708114, arrivals 146/97. -/
theorem cell11_arrivals :
    iter 146 3940708114 = 1 ∧ iter 97 35466373025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3940708114 ↔ P 35466373025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3940708114 ≠ iter k 35466373025 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1670: u = 7331 + 1670*8192 = 13687971, B = 7884271378, arrivals 125/147. -/
theorem cell12_arrivals :
    iter 125 7884271378 = 1 ∧ iter 147 70958442401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7884271378 ↔ P 70958442401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 146, value 2. -/
theorem cell12_meet : iter 146 7884271378 = iter 146 70958442401 := by
  decide +kernel
/-- Cell 13 at j = 1670: u = 3235 + 1670*16384 = 27364515, B = 15761960722, arrivals 153/199. -/
theorem cell13_arrivals :
    iter 153 15761960722 = 1 ∧ iter 199 141857646497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15761960722 ↔ P 141857646497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 198, value 2. -/
theorem cell13_meet : iter 198 15761960722 = iter 198 141857646497 := by
  decide +kernel
/-- Cell 14 at j = 1670: u = 11427 + 1670*32768 = 54733987, B = 31526776594, arrivals 135/249. -/
theorem cell14_arrivals :
    iter 135 31526776594 = 1 ∧ iter 249 283740989345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31526776594 ↔ P 283740989345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 248, value 2. -/
theorem cell14_meet : iter 248 31526776594 = iter 248 283740989345 := by
  decide +kernel
/-- Cell 16 at j = 1670: u = 27811 + 1670*131072 = 218918051, B = 126096797458, arrivals 137/118. -/
theorem cell16_arrivals :
    iter 137 126096797458 = 1 ∧ iter 118 1134871177121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126096797458 ↔ P 1134871177121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 126096797458 ≠ iter k 1134871177121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1670: u = 224419 + 1670*262144 = 438004899, B = 252290821906, arrivals 152/184. -/
theorem cell17_arrivals :
    iter 152 252290821906 = 1 ∧ iter 184 2270617397153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252290821906 ↔ P 2270617397153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 252290821906 = iter 183 2270617397153 := by
  decide +kernel
/-- Cell 18 at j = 1670: u = 93347 + 1670*524288 = 875654307, B = 504376880914, arrivals 139/215. -/
theorem cell18_arrivals :
    iter 139 504376880914 = 1 ∧ iter 215 4539391928225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504376880914 ↔ P 4539391928225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 214, value 2. -/
theorem cell18_meet : iter 214 504376880914 = iter 214 4539391928225 := by
  decide +kernel
/-- Cell 28 at j = 1670: u = 409824419 + 1670*452984832 = 756894493859, B = 435971228462866, arrivals 247/247. -/
theorem cell28_arrivals :
    iter 247 435971228462866 = 1 ∧ iter 247 3923741056165793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435971228462866 ↔ P 3923741056165793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 71, value 9237874385. -/
theorem cell28_meet : iter 71 435971228462866 = iter 71 3923741056165793 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1670: [0, 3, 4, 10, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1923922 ≠ iter k 17315297 ∧
    iter k 15397138 ≠ iter k 138574241 ∧
    iter k 30792466 ≠ iter k 277132193 ∧
    iter k 1970106130 ≠ iter k 17730955169 ∧
    iter k 3940708114 ≠ iter k 35466373025 ∧
    iter k 126096797458 ≠ iter k 1134871177121 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1670

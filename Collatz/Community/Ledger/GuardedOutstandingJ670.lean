set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 670.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 670, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 670 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 670.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ670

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










/-- Cell 0 at j = 670: u = 0 + 670*2 = 1340, B = 771922, arrivals 145/107. -/
theorem cell0_arrivals :
    iter 145 771922 = 1 ∧ iter 107 6947297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771922 ↔ P 6947297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 771922 = iter 144 6947297 := by
  decide +kernel
/-- Cell 1 at j = 670: u = 1 + 670*4 = 2681, B = 1544338, arrivals 127/165. -/
theorem cell1_arrivals :
    iter 127 1544338 = 1 ∧ iter 165 13899041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1544338 ↔ P 13899041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 164, value 2. -/
theorem cell1_meet : iter 164 1544338 = iter 164 13899041 := by
  decide +kernel
/-- Cell 2 at j = 670: u = 7 + 670*8 = 5367, B = 3091474, arrivals 147/166. -/
theorem cell2_arrivals :
    iter 147 3091474 = 1 ∧ iter 166 27823265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3091474 ↔ P 27823265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3091474 ≠ iter k 27823265 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 670: u = 11 + 670*16 = 10731, B = 6181138, arrivals 137/72. -/
theorem cell3_arrivals :
    iter 137 6181138 = 1 ∧ iter 72 55630241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6181138 ↔ P 55630241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6181138 ≠ iter k 55630241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 670: u = 19 + 670*32 = 21459, B = 12360466, arrivals 73/141. -/
theorem cell4_arrivals :
    iter 73 12360466 = 1 ∧ iter 141 111244193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12360466 ↔ P 111244193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 12360466 = iter 140 111244193 := by
  decide +kernel
/-- Cell 5 at j = 670: u = 3 + 670*64 = 42883, B = 24700690, arrivals 131/93. -/
theorem cell5_arrivals :
    iter 131 24700690 = 1 ∧ iter 93 222306209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24700690 ↔ P 222306209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 130, value 2. -/
theorem cell5_meet : iter 130 24700690 = iter 130 222306209 := by
  decide +kernel
/-- Cell 6 at j = 670: u = 99 + 670*128 = 85859, B = 49454866, arrivals 216/132. -/
theorem cell6_arrivals :
    iter 216 49454866 = 1 ∧ iter 132 445093793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49454866 ↔ P 445093793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 215, value 2. -/
theorem cell6_meet : iter 215 49454866 = iter 215 445093793 := by
  decide +kernel
/-- Cell 7 at j = 670: u = 35 + 670*256 = 171555, B = 98815762, arrivals 114/152. -/
theorem cell7_arrivals :
    iter 114 98815762 = 1 ∧ iter 152 889341857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98815762 ↔ P 889341857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 151, value 2. -/
theorem cell7_meet : iter 151 98815762 = iter 151 889341857 := by
  decide +kernel
/-- Cell 8 at j = 670: u = 419 + 670*512 = 343459, B = 197832466, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 197832466 = 1 ∧ iter 145 1780492193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197832466 ↔ P 1780492193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 22281284. -/
theorem cell8_meet : iter 19 197832466 = iter 19 1780492193 := by
  decide +kernel
/-- Cell 9 at j = 670: u = 675 + 670*1024 = 686755, B = 395570962, arrivals 154/146. -/
theorem cell9_arrivals :
    iter 154 395570962 = 1 ∧ iter 146 3560138657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395570962 ↔ P 3560138657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 395570962 = iter 153 3560138657 := by
  decide +kernel
/-- Cell 10 at j = 670: u = 163 + 670*2048 = 1372323, B = 790458130, arrivals 136/98. -/
theorem cell10_arrivals :
    iter 136 790458130 = 1 ∧ iter 98 7114123169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790458130 ↔ P 7114123169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 790458130 = iter 135 7114123169 := by
  decide +kernel
/-- Cell 11 at j = 670: u = 1187 + 670*4096 = 2745507, B = 1581412114, arrivals 137/221. -/
theorem cell11_arrivals :
    iter 137 1581412114 = 1 ∧ iter 221 14232709025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1581412114 ↔ P 14232709025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 220, value 2. -/
theorem cell11_meet : iter 220 1581412114 = iter 220 14232709025 := by
  decide +kernel
/-- Cell 12 at j = 670: u = 7331 + 670*8192 = 5495971, B = 3165679378, arrivals 157/119. -/
theorem cell12_arrivals :
    iter 157 3165679378 = 1 ∧ iter 119 28491114401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3165679378 ↔ P 28491114401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 3165679378 = iter 156 28491114401 := by
  decide +kernel
/-- Cell 13 at j = 670: u = 3235 + 670*16384 = 10980515, B = 6324776722, arrivals 158/242. -/
theorem cell13_arrivals :
    iter 158 6324776722 = 1 ∧ iter 242 56922990497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6324776722 ↔ P 56922990497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 241, value 2. -/
theorem cell13_meet : iter 241 6324776722 = iter 241 56922990497 := by
  decide +kernel
/-- Cell 14 at j = 670: u = 11427 + 670*32768 = 21965987, B = 12652408594, arrivals 121/186. -/
theorem cell14_arrivals :
    iter 121 12652408594 = 1 ∧ iter 186 113871677345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12652408594 ↔ P 113871677345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12652408594 ≠ iter k 113871677345 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 670: u = 27811 + 670*131072 = 87846051, B = 50599325458, arrivals 161/169. -/
theorem cell16_arrivals :
    iter 161 50599325458 = 1 ∧ iter 169 455393929121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50599325458 ↔ P 455393929121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 2. -/
theorem cell16_meet : iter 168 50599325458 = iter 168 455393929121 := by
  decide +kernel
/-- Cell 17 at j = 670: u = 224419 + 670*262144 = 175860899, B = 101295877906, arrivals 143/154. -/
theorem cell17_arrivals :
    iter 143 101295877906 = 1 ∧ iter 154 911662901153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101295877906 ↔ P 911662901153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 101295877906 ≠ iter k 911662901153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 670: u = 93347 + 670*524288 = 351366307, B = 202386992914, arrivals 171/247. -/
theorem cell18_arrivals :
    iter 171 202386992914 = 1 ∧ iter 247 1821482936225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202386992914 ↔ P 1821482936225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 246, value 2. -/
theorem cell18_meet : iter 246 202386992914 = iter 246 1821482936225 := by
  decide +kernel
/-- Cell 28 at j = 670: u = 409824419 + 670*452984832 = 303909661859, B = 175051965230866, arrivals 298/355. -/
theorem cell28_arrivals :
    iter 298 175051965230866 = 1 ∧ iter 355 1575467687077793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175051965230866 ↔ P 1575467687077793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 175051965230866 ≠ iter k 1575467687077793 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 670: [2, 3, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3091474 ≠ iter k 27823265 ∧
    iter k 6181138 ≠ iter k 55630241 ∧
    iter k 12652408594 ≠ iter k 113871677345 ∧
    iter k 101295877906 ≠ iter k 911662901153 ∧
    iter k 175051965230866 ≠ iter k 1575467687077793 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ670

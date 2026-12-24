set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 199.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 199, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 199 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 199.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ199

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










/-- Cell 0 at j = 199: u = 0 + 199*2 = 398, B = 229330, arrivals 129/156. -/
theorem cell0_arrivals :
    iter 129 229330 = 1 ∧ iter 156 2063969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229330 ↔ P 2063969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 229330 ≠ iter k 2063969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 199: u = 1 + 199*4 = 797, B = 459154, arrivals 57/130. -/
theorem cell1_arrivals :
    iter 57 459154 = 1 ∧ iter 130 4132385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459154 ↔ P 4132385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 459154 ≠ iter k 4132385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 199: u = 7 + 199*8 = 1599, B = 921106, arrivals 74/74. -/
theorem cell2_arrivals :
    iter 74 921106 = 1 ∧ iter 74 8289953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921106 ↔ P 8289953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 19, value 103742. -/
theorem cell2_meet : iter 19 921106 = iter 19 8289953 := by
  decide +kernel
/-- Cell 3 at j = 199: u = 11 + 199*16 = 3195, B = 1840402, arrivals 94/67. -/
theorem cell3_arrivals :
    iter 94 1840402 = 1 ∧ iter 67 16563617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1840402 ↔ P 16563617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1840402 ≠ iter k 16563617 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 199: u = 19 + 199*32 = 6387, B = 3678994, arrivals 95/114. -/
theorem cell4_arrivals :
    iter 95 3678994 = 1 ∧ iter 114 33110945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3678994 ↔ P 33110945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3678994 ≠ iter k 33110945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 199: u = 3 + 199*64 = 12739, B = 7337746, arrivals 115/115. -/
theorem cell5_arrivals :
    iter 115 7337746 = 1 ∧ iter 115 66039713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7337746 ↔ P 66039713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 2091899. -/
theorem cell5_meet : iter 24 7337746 = iter 24 66039713 := by
  decide +kernel
/-- Cell 6 at j = 199: u = 99 + 199*128 = 25571, B = 14728978, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 14728978 = 1 ∧ iter 127 132560801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14728978 ↔ P 132560801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 373673. -/
theorem cell6_meet : iter 37 14728978 = iter 37 132560801 := by
  decide +kernel
/-- Cell 7 at j = 199: u = 35 + 199*256 = 50979, B = 29363986, arrivals 128/120. -/
theorem cell7_arrivals :
    iter 128 29363986 = 1 ∧ iter 120 264275873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29363986 ↔ P 264275873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 127, value 2. -/
theorem cell7_meet : iter 127 29363986 = iter 127 264275873 := by
  decide +kernel
/-- Cell 8 at j = 199: u = 419 + 199*512 = 102307, B = 58928914, arrivals 137/175. -/
theorem cell8_arrivals :
    iter 137 58928914 = 1 ∧ iter 175 530360225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58928914 ↔ P 530360225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 174, value 2. -/
theorem cell8_meet : iter 174 58928914 = iter 174 530360225 := by
  decide +kernel
/-- Cell 9 at j = 199: u = 675 + 199*1024 = 204451, B = 117763858, arrivals 73/176. -/
theorem cell9_arrivals :
    iter 73 117763858 = 1 ∧ iter 176 1059874721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117763858 ↔ P 1059874721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 117763858 ≠ iter k 1059874721 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 199: u = 163 + 199*2048 = 407715, B = 234843922, arrivals 158/261. -/
theorem cell10_arrivals :
    iter 158 234843922 = 1 ∧ iter 261 2113595297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234843922 ↔ P 2113595297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 234843922 ≠ iter k 2113595297 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 199: u = 1187 + 199*4096 = 816291, B = 470183698, arrivals 86/121. -/
theorem cell11_arrivals :
    iter 86 470183698 = 1 ∧ iter 121 4231653281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470183698 ↔ P 4231653281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 470183698 ≠ iter k 4231653281 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 199: u = 7331 + 199*8192 = 1637539, B = 943222546, arrivals 68/95. -/
theorem cell12_arrivals :
    iter 68 943222546 = 1 ∧ iter 95 8489002913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943222546 ↔ P 8489002913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 943222546 ≠ iter k 8489002913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 199: u = 3235 + 199*16384 = 3263651, B = 1879863058, arrivals 161/123. -/
theorem cell13_arrivals :
    iter 161 1879863058 = 1 ∧ iter 123 16918767521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1879863058 ↔ P 16918767521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 160, value 2. -/
theorem cell13_meet : iter 160 1879863058 = iter 160 16918767521 := by
  decide +kernel
/-- Cell 14 at j = 199: u = 11427 + 199*32768 = 6532259, B = 3762581266, arrivals 319/181. -/
theorem cell14_arrivals :
    iter 319 3762581266 = 1 ∧ iter 181 33863231393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3762581266 ↔ P 33863231393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 318, value 2. -/
theorem cell14_meet : iter 318 3762581266 = iter 318 33863231393 := by
  decide +kernel
/-- Cell 16 at j = 199: u = 27811 + 199*131072 = 26111139, B = 15040016146, arrivals 202/202. -/
theorem cell16_arrivals :
    iter 202 15040016146 = 1 ∧ iter 202 135360145313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15040016146 ↔ P 135360145313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 50246669. -/
theorem cell16_meet : iter 32 15040016146 = iter 32 135360145313 := by
  decide +kernel
/-- Cell 17 at j = 199: u = 224419 + 199*262144 = 52391075, B = 30177259282, arrivals 157/100. -/
theorem cell17_arrivals :
    iter 157 30177259282 = 1 ∧ iter 100 271595333537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30177259282 ↔ P 271595333537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 30177259282 ≠ iter k 271595333537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 199: u = 93347 + 199*524288 = 104426659, B = 60149755666, arrivals 185/158. -/
theorem cell18_arrivals :
    iter 185 60149755666 = 1 ∧ iter 158 541347800993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60149755666 ↔ P 541347800993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 60149755666 ≠ iter k 541347800993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 199: u = 409824419 + 199*452984832 = 90553805987, B = 52158992248594, arrivals 217/255. -/
theorem cell28_arrivals :
    iter 217 52158992248594 = 1 ∧ iter 255 469430930237345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52158992248594 ↔ P 469430930237345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 254, value 2. -/
theorem cell28_meet : iter 254 52158992248594 = iter 254 469430930237345 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 199: [0, 1, 3, 4, 9, 10, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 229330 ≠ iter k 2063969 ∧
    iter k 459154 ≠ iter k 4132385 ∧
    iter k 1840402 ≠ iter k 16563617 ∧
    iter k 3678994 ≠ iter k 33110945 ∧
    iter k 117763858 ≠ iter k 1059874721 ∧
    iter k 234843922 ≠ iter k 2113595297 ∧
    iter k 470183698 ≠ iter k 4231653281 ∧
    iter k 943222546 ≠ iter k 8489002913 ∧
    iter k 30177259282 ≠ iter k 271595333537 ∧
    iter k 60149755666 ≠ iter k 541347800993 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ199

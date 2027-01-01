set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 133.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 133, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 133 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 133.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ133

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










/-- Cell 0 at j = 133: u = 0 + 133*2 = 266, B = 153298, arrivals 103/57. -/
theorem cell0_arrivals :
    iter 103 153298 = 1 ∧ iter 57 1379681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153298 ↔ P 1379681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 153298 = iter 102 1379681 := by
  decide +kernel
/-- Cell 1 at j = 133: u = 1 + 133*4 = 533, B = 307090, arrivals 58/85. -/
theorem cell1_arrivals :
    iter 58 307090 = 1 ∧ iter 85 2763809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307090 ↔ P 2763809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 307090 ≠ iter k 2763809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 133: u = 7 + 133*8 = 1071, B = 616978, arrivals 94/151. -/
theorem cell2_arrivals :
    iter 94 616978 = 1 ∧ iter 151 5552801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616978 ↔ P 5552801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 616978 ≠ iter k 5552801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 133: u = 11 + 133*16 = 2139, B = 1232146, arrivals 125/109. -/
theorem cell3_arrivals :
    iter 125 1232146 = 1 ∧ iter 109 11089313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1232146 ↔ P 11089313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 124, value 2. -/
theorem cell3_meet : iter 124 1232146 = iter 124 11089313 := by
  decide +kernel
/-- Cell 4 at j = 133: u = 19 + 133*32 = 4275, B = 2462482, arrivals 126/134. -/
theorem cell4_arrivals :
    iter 126 2462482 = 1 ∧ iter 134 22162337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2462482 ↔ P 22162337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 2462482 = iter 133 22162337 := by
  decide +kernel
/-- Cell 5 at j = 133: u = 3 + 133*64 = 8515, B = 4904722, arrivals 135/97. -/
theorem cell5_arrivals :
    iter 135 4904722 = 1 ∧ iter 97 44142497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4904722 ↔ P 44142497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 4904722 = iter 134 44142497 := by
  decide +kernel
/-- Cell 6 at j = 133: u = 99 + 133*128 = 17123, B = 9862930, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 9862930 = 1 ∧ iter 98 88766369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9862930 ↔ P 88766369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 65, value 13376. -/
theorem cell6_meet : iter 65 9862930 = iter 65 88766369 := by
  decide +kernel
/-- Cell 7 at j = 133: u = 35 + 133*256 = 34083, B = 19631890, arrivals 118/99. -/
theorem cell7_arrivals :
    iter 118 19631890 = 1 ∧ iter 99 176687009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19631890 ↔ P 176687009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 19631890 ≠ iter k 176687009 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 133: u = 419 + 133*512 = 68515, B = 39464722, arrivals 114/138. -/
theorem cell8_arrivals :
    iter 114 39464722 = 1 ∧ iter 138 355182497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39464722 ↔ P 355182497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 39464722 = iter 137 355182497 := by
  decide +kernel
/-- Cell 9 at j = 133: u = 675 + 133*1024 = 136867, B = 78835474, arrivals 139/131. -/
theorem cell9_arrivals :
    iter 139 78835474 = 1 ∧ iter 131 709519265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78835474 ↔ P 709519265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 78835474 = iter 138 709519265 := by
  decide +kernel
/-- Cell 10 at j = 133: u = 163 + 133*2048 = 272547, B = 156987154, arrivals 75/140. -/
theorem cell10_arrivals :
    iter 75 156987154 = 1 ∧ iter 140 1412884385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156987154 ↔ P 1412884385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 156987154 ≠ iter k 1412884385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 133: u = 1187 + 133*4096 = 545955, B = 314470162, arrivals 206/117. -/
theorem cell11_arrivals :
    iter 206 314470162 = 1 ∧ iter 117 2830231457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314470162 ↔ P 2830231457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 314470162 ≠ iter k 2830231457 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 133: u = 7331 + 133*8192 = 1096867, B = 631795474, arrivals 118/134. -/
theorem cell12_arrivals :
    iter 118 631795474 = 1 ∧ iter 134 5686159265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631795474 ↔ P 5686159265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 133, value 2. -/
theorem cell12_meet : iter 133 631795474 = iter 133 5686159265 := by
  decide +kernel
/-- Cell 13 at j = 133: u = 3235 + 133*16384 = 2182307, B = 1257008914, arrivals 181/105. -/
theorem cell13_arrivals :
    iter 181 1257008914 = 1 ∧ iter 105 11313080225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1257008914 ↔ P 11313080225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 1257008914 = iter 180 11313080225 := by
  decide +kernel
/-- Cell 14 at j = 133: u = 11427 + 133*32768 = 4369571, B = 2516872978, arrivals 98/136. -/
theorem cell14_arrivals :
    iter 98 2516872978 = 1 ∧ iter 136 22651856801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2516872978 ↔ P 22651856801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 135, value 2. -/
theorem cell14_meet : iter 135 2516872978 = iter 135 22651856801 := by
  decide +kernel
/-- Cell 16 at j = 133: u = 27811 + 133*131072 = 17460387, B = 10057182994, arrivals 100/184. -/
theorem cell16_arrivals :
    iter 100 10057182994 = 1 ∧ iter 184 90514646945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10057182994 ↔ P 90514646945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 10057182994 = iter 183 90514646945 := by
  decide +kernel
/-- Cell 17 at j = 133: u = 224419 + 133*262144 = 35089571, B = 20211592978, arrivals 147/258. -/
theorem cell17_arrivals :
    iter 147 20211592978 = 1 ∧ iter 258 181904336801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20211592978 ↔ P 181904336801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 20211592978 ≠ iter k 181904336801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 133: u = 93347 + 133*524288 = 69823651, B = 40218423058, arrivals 278/156. -/
theorem cell18_arrivals :
    iter 278 40218423058 = 1 ∧ iter 156 361965807521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40218423058 ↔ P 361965807521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 277, value 2. -/
theorem cell18_meet : iter 277 40218423058 = iter 277 361965807521 := by
  decide +kernel
/-- Cell 28 at j = 133: u = 409824419 + 133*452984832 = 60656807075, B = 34938320875282, arrivals 129/321. -/
theorem cell28_arrivals :
    iter 129 34938320875282 = 1 ∧ iter 321 314444887877537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34938320875282 ↔ P 314444887877537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 320, value 2. -/
theorem cell28_meet : iter 320 34938320875282 = iter 320 314444887877537 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 133: [1, 2, 7, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 307090 ≠ iter k 2763809 ∧
    iter k 616978 ≠ iter k 5552801 ∧
    iter k 19631890 ≠ iter k 176687009 ∧
    iter k 156987154 ≠ iter k 1412884385 ∧
    iter k 314470162 ≠ iter k 2830231457 ∧
    iter k 20211592978 ≠ iter k 181904336801 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ133

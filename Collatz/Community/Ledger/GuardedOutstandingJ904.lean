set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 904.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 904, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 904 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 904.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ904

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










/-- Cell 0 at j = 904: u = 0 + 904*2 = 1808, B = 1041490, arrivals 136/166. -/
theorem cell0_arrivals :
    iter 136 1041490 = 1 ∧ iter 166 9373409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041490 ↔ P 9373409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 165, value 2. -/
theorem cell0_meet : iter 165 1041490 = iter 165 9373409 := by
  decide +kernel
/-- Cell 1 at j = 904: u = 1 + 904*4 = 3617, B = 2083474, arrivals 72/121. -/
theorem cell1_arrivals :
    iter 72 2083474 = 1 ∧ iter 121 18751265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2083474 ↔ P 18751265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2083474 ≠ iter k 18751265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 904: u = 7 + 904*8 = 7239, B = 4169746, arrivals 130/122. -/
theorem cell2_arrivals :
    iter 130 4169746 = 1 ∧ iter 122 37527713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4169746 ↔ P 37527713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 4169746 = iter 129 37527713 := by
  decide +kernel
/-- Cell 3 at j = 904: u = 11 + 904*16 = 14475, B = 8337682, arrivals 77/123. -/
theorem cell3_arrivals :
    iter 77 8337682 = 1 ∧ iter 123 75039137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8337682 ↔ P 75039137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 8337682 = iter 122 75039137 := by
  decide +kernel
/-- Cell 4 at j = 904: u = 19 + 904*32 = 28947, B = 16673554, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 16673554 = 1 ∧ iter 132 150061985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16673554 ↔ P 150061985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 39, value 105752. -/
theorem cell4_meet : iter 39 16673554 = iter 39 150061985 := by
  decide +kernel
/-- Cell 5 at j = 904: u = 3 + 904*64 = 57859, B = 33326866, arrivals 95/95. -/
theorem cell5_arrivals :
    iter 95 33326866 = 1 ∧ iter 95 299941793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33326866 ↔ P 299941793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 17615. -/
theorem cell5_meet : iter 41 33326866 = iter 41 299941793 := by
  decide +kernel
/-- Cell 6 at j = 904: u = 99 + 904*128 = 115811, B = 66707218, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 66707218 = 1 ∧ iter 134 600364961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66707218 ↔ P 600364961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 2817389. -/
theorem cell6_meet : iter 22 66707218 = iter 22 600364961 := by
  decide +kernel
/-- Cell 7 at j = 904: u = 35 + 904*256 = 231459, B = 133320466, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 133320466 = 1 ∧ iter 111 1199884193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133320466 ↔ P 1199884193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13347101. -/
theorem cell7_meet : iter 16 133320466 = iter 16 1199884193 := by
  decide +kernel
/-- Cell 8 at j = 904: u = 419 + 904*512 = 463267, B = 266841874, arrivals 182/182. -/
theorem cell8_arrivals :
    iter 182 266841874 = 1 ∧ iter 182 2401576865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266841874 ↔ P 2401576865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 20035739. -/
theorem cell8_meet : iter 18 266841874 = iter 18 2401576865 := by
  decide +kernel
/-- Cell 9 at j = 904: u = 675 + 904*1024 = 926371, B = 533589778, arrivals 99/99. -/
theorem cell9_arrivals :
    iter 99 533589778 = 1 ∧ iter 99 4802308001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533589778 ↔ P 4802308001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 11268119. -/
theorem cell9_meet : iter 23 533589778 = iter 23 4802308001 := by
  decide +kernel
/-- Cell 10 at j = 904: u = 163 + 904*2048 = 1851555, B = 1066495762, arrivals 146/214. -/
theorem cell10_arrivals :
    iter 146 1066495762 = 1 ∧ iter 214 9598461857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066495762 ↔ P 9598461857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 1066495762 = iter 213 9598461857 := by
  decide +kernel
/-- Cell 11 at j = 904: u = 1187 + 904*4096 = 3703971, B = 2133487378, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 2133487378 = 1 ∧ iter 115 19201386401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2133487378 ↔ P 19201386401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 501167. -/
theorem cell11_meet : iter 39 2133487378 = iter 39 19201386401 := by
  decide +kernel
/-- Cell 12 at j = 904: u = 7331 + 904*8192 = 7412899, B = 4269829906, arrivals 67/216. -/
theorem cell12_arrivals :
    iter 67 4269829906 = 1 ∧ iter 216 38428469153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4269829906 ↔ P 38428469153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4269829906 ≠ iter k 38428469153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 904: u = 3235 + 904*16384 = 14814371, B = 8533077778, arrivals 149/233. -/
theorem cell13_arrivals :
    iter 149 8533077778 = 1 ∧ iter 233 76797700001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8533077778 ↔ P 76797700001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 232, value 2. -/
theorem cell13_meet : iter 232 8533077778 = iter 232 76797700001 := by
  decide +kernel
/-- Cell 14 at j = 904: u = 11427 + 904*32768 = 29633699, B = 17069010706, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 17069010706 = 1 ∧ iter 134 153621096353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17069010706 ↔ P 153621096353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 114050531. -/
theorem cell14_meet : iter 31 17069010706 = iter 31 153621096353 := by
  decide +kernel
/-- Cell 16 at j = 904: u = 27811 + 904*131072 = 118516899, B = 68265733906, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 68265733906 = 1 ∧ iter 190 614391605153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68265733906 ↔ P 614391605153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 70, value 8678972. -/
theorem cell16_meet : iter 70 68265733906 = iter 70 614391605153 := by
  decide +kernel
/-- Cell 17 at j = 904: u = 224419 + 904*262144 = 237202595, B = 136628694802, arrivals 153/191. -/
theorem cell17_arrivals :
    iter 153 136628694802 = 1 ∧ iter 191 1229658253217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136628694802 ↔ P 1229658253217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 136628694802 = iter 190 1229658253217 := by
  decide +kernel
/-- Cell 18 at j = 904: u = 93347 + 904*524288 = 474049699, B = 273052626706, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 273052626706 = 1 ∧ iter 138 2457473640353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273052626706 ↔ P 2457473640353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 55, value 6421376. -/
theorem cell18_meet : iter 55 273052626706 = iter 55 2457473640353 := by
  decide +kernel
/-- Cell 28 at j = 904: u = 409824419 + 904*452984832 = 409908112547, B = 236107072827154, arrivals 235/143. -/
theorem cell28_arrivals :
    iter 235 236107072827154 = 1 ∧ iter 143 2124963655444385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236107072827154 ↔ P 2124963655444385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 234, value 2. -/
theorem cell28_meet : iter 234 236107072827154 = iter 234 2124963655444385 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 904: [1, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2083474 ≠ iter k 18751265 ∧
    iter k 4269829906 ≠ iter k 38428469153 :=
  ⟨cell1_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ904

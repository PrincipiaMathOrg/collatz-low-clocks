set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1779.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1779, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1779 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1779.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1779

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










/-- Cell 0 at j = 1779: u = 0 + 1779*2 = 3558, B = 2049490, arrivals 75/140. -/
theorem cell0_arrivals :
    iter 75 2049490 = 1 ∧ iter 140 18445409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2049490 ↔ P 18445409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2049490 ≠ iter k 18445409 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1779: u = 1 + 1779*4 = 7117, B = 4099474, arrivals 57/149. -/
theorem cell1_arrivals :
    iter 57 4099474 = 1 ∧ iter 149 36895265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4099474 ↔ P 36895265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 148, value 2. -/
theorem cell1_meet : iter 148 4099474 = iter 148 36895265 := by
  decide +kernel
/-- Cell 2 at j = 1779: u = 7 + 1779*8 = 14239, B = 8201746, arrivals 85/77. -/
theorem cell2_arrivals :
    iter 85 8201746 = 1 ∧ iter 77 73815713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8201746 ↔ P 73815713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 84, value 2. -/
theorem cell2_meet : iter 84 8201746 = iter 84 73815713 := by
  decide +kernel
/-- Cell 3 at j = 1779: u = 11 + 1779*16 = 28475, B = 16401682, arrivals 151/162. -/
theorem cell3_arrivals :
    iter 151 16401682 = 1 ∧ iter 162 147615137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16401682 ↔ P 147615137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16401682 ≠ iter k 147615137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1779: u = 19 + 1779*32 = 56947, B = 32801554, arrivals 217/144. -/
theorem cell4_arrivals :
    iter 217 32801554 = 1 ∧ iter 144 295213985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32801554 ↔ P 295213985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32801554 ≠ iter k 295213985 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1779: u = 3 + 1779*64 = 113859, B = 65582866, arrivals 218/126. -/
theorem cell5_arrivals :
    iter 218 65582866 = 1 ∧ iter 126 590245793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65582866 ↔ P 590245793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 217, value 2. -/
theorem cell5_meet : iter 217 65582866 = iter 217 590245793 := by
  decide +kernel
/-- Cell 6 at j = 1779: u = 99 + 1779*128 = 227811, B = 131219218, arrivals 78/127. -/
theorem cell6_arrivals :
    iter 78 131219218 = 1 ∧ iter 127 1180972961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131219218 ↔ P 1180972961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 131219218 ≠ iter k 1180972961 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1779: u = 35 + 1779*256 = 455459, B = 262344466, arrivals 82/82. -/
theorem cell7_arrivals :
    iter 82 262344466 = 1 ∧ iter 82 2361100193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262344466 ↔ P 2361100193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 88641236. -/
theorem cell7_meet : iter 19 262344466 = iter 19 2361100193 := by
  decide +kernel
/-- Cell 8 at j = 1779: u = 419 + 1779*512 = 911267, B = 524889874, arrivals 129/148. -/
theorem cell8_arrivals :
    iter 129 524889874 = 1 ∧ iter 148 4724008865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524889874 ↔ P 4724008865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 524889874 ≠ iter k 4724008865 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1779: u = 675 + 1779*1024 = 1822371, B = 1049685778, arrivals 81/176. -/
theorem cell9_arrivals :
    iter 81 1049685778 = 1 ∧ iter 176 9447172001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049685778 ↔ P 9447172001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1049685778 ≠ iter k 9447172001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1779: u = 163 + 1779*2048 = 3643555, B = 2098687762, arrivals 158/158. -/
theorem cell10_arrivals :
    iter 158 2098687762 = 1 ∧ iter 158 18888189857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2098687762 ↔ P 18888189857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 92, value 47. -/
theorem cell10_meet : iter 92 2098687762 = iter 92 18888189857 := by
  decide +kernel
/-- Cell 11 at j = 1779: u = 1187 + 1779*4096 = 7287971, B = 4197871378, arrivals 178/205. -/
theorem cell11_arrivals :
    iter 178 4197871378 = 1 ∧ iter 205 37780842401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4197871378 ↔ P 37780842401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4197871378 ≠ iter k 37780842401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1779: u = 7331 + 1779*8192 = 14580899, B = 8398597906, arrivals 179/152. -/
theorem cell12_arrivals :
    iter 179 8398597906 = 1 ∧ iter 152 75587381153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8398597906 ↔ P 75587381153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8398597906 ≠ iter k 75587381153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1779: u = 3235 + 1779*16384 = 29150371, B = 16790613778, arrivals 153/180. -/
theorem cell13_arrivals :
    iter 153 16790613778 = 1 ∧ iter 180 151115524001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16790613778 ↔ P 151115524001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16790613778 ≠ iter k 151115524001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1779: u = 11427 + 1779*32768 = 58305699, B = 33584082706, arrivals 181/170. -/
theorem cell14_arrivals :
    iter 181 33584082706 = 1 ∧ iter 170 302256744353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33584082706 ↔ P 302256744353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33584082706 ≠ iter k 302256744353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1779: u = 27811 + 1779*131072 = 233204899, B = 134326021906, arrivals 210/183. -/
theorem cell16_arrivals :
    iter 210 134326021906 = 1 ∧ iter 183 1208934197153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134326021906 ↔ P 1208934197153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 134326021906 ≠ iter k 1208934197153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1779: u = 224419 + 1779*262144 = 466578595, B = 268749270802, arrivals 138/176. -/
theorem cell17_arrivals :
    iter 138 268749270802 = 1 ∧ iter 176 2418743437217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268749270802 ↔ P 2418743437217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 268749270802 = iter 175 2418743437217 := by
  decide +kernel
/-- Cell 18 at j = 1779: u = 93347 + 1779*524288 = 932801699, B = 537293778706, arrivals 250/158. -/
theorem cell18_arrivals :
    iter 250 537293778706 = 1 ∧ iter 158 4835644008353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537293778706 ↔ P 4835644008353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 249, value 2. -/
theorem cell18_meet : iter 249 537293778706 = iter 249 4835644008353 := by
  decide +kernel
/-- Cell 28 at j = 1779: u = 409824419 + 1779*452984832 = 806269840547, B = 464411428155154, arrivals 231/182. -/
theorem cell28_arrivals :
    iter 231 464411428155154 = 1 ∧ iter 182 4179702853396385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464411428155154 ↔ P 4179702853396385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 464411428155154 ≠ iter k 4179702853396385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 1779: [0, 3, 4, 6, 8, 9, 11, 12, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2049490 ≠ iter k 18445409 ∧
    iter k 16401682 ≠ iter k 147615137 ∧
    iter k 32801554 ≠ iter k 295213985 ∧
    iter k 131219218 ≠ iter k 1180972961 ∧
    iter k 524889874 ≠ iter k 4724008865 ∧
    iter k 1049685778 ≠ iter k 9447172001 ∧
    iter k 4197871378 ≠ iter k 37780842401 ∧
    iter k 8398597906 ≠ iter k 75587381153 ∧
    iter k 16790613778 ≠ iter k 151115524001 ∧
    iter k 33584082706 ≠ iter k 302256744353 ∧
    iter k 134326021906 ≠ iter k 1208934197153 ∧
    iter k 464411428155154 ≠ iter k 4179702853396385 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1779

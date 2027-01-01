set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4133.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4133, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4133 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4133.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4133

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










/-- Cell 0 at j = 4133: u = 0 + 4133*2 = 8266, B = 4761298, arrivals 97/116. -/
theorem cell0_arrivals :
    iter 97 4761298 = 1 ∧ iter 116 42851681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4761298 ↔ P 42851681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4761298 ≠ iter k 42851681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4133: u = 1 + 4133*4 = 16533, B = 9523090, arrivals 128/101. -/
theorem cell1_arrivals :
    iter 128 9523090 = 1 ∧ iter 101 85707809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9523090 ↔ P 85707809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9523090 ≠ iter k 85707809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4133: u = 7 + 4133*8 = 33071, B = 19048978, arrivals 118/175. -/
theorem cell2_arrivals :
    iter 118 19048978 = 1 ∧ iter 175 171440801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19048978 ↔ P 171440801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19048978 ≠ iter k 171440801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4133: u = 11 + 4133*16 = 66139, B = 38096146, arrivals 119/100. -/
theorem cell3_arrivals :
    iter 119 38096146 = 1 ∧ iter 100 342865313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38096146 ↔ P 342865313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38096146 ≠ iter k 342865313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4133: u = 19 + 4133*32 = 132275, B = 76190482, arrivals 177/177. -/
theorem cell4_arrivals :
    iter 177 76190482 = 1 ∧ iter 177 685714337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76190482 ↔ P 685714337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 2072. -/
theorem cell4_meet : iter 96 76190482 = iter 96 685714337 := by
  decide +kernel
/-- Cell 5 at j = 4133: u = 3 + 4133*64 = 264515, B = 152360722, arrivals 205/89. -/
theorem cell5_arrivals :
    iter 205 152360722 = 1 ∧ iter 89 1371246497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152360722 ↔ P 1371246497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 204, value 2. -/
theorem cell5_meet : iter 204 152360722 = iter 204 1371246497 := by
  decide +kernel
/-- Cell 6 at j = 4133: u = 99 + 4133*128 = 529123, B = 304774930, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 304774930 = 1 ∧ iter 103 2742974369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304774930 ↔ P 2742974369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 86887424. -/
theorem cell6_meet : iter 24 304774930 = iter 24 2742974369 := by
  decide +kernel
/-- Cell 7 at j = 4133: u = 35 + 4133*256 = 1058083, B = 609455890, arrivals 161/123. -/
theorem cell7_arrivals :
    iter 161 609455890 = 1 ∧ iter 123 5485103009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609455890 ↔ P 5485103009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 160, value 2. -/
theorem cell7_meet : iter 160 609455890 = iter 160 5485103009 := by
  decide +kernel
/-- Cell 8 at j = 4133: u = 419 + 4133*512 = 2116515, B = 1219112722, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 1219112722 = 1 ∧ iter 181 10972014497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1219112722 ↔ P 10972014497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 90, value 8729. -/
theorem cell8_meet : iter 90 1219112722 = iter 90 10972014497 := by
  decide +kernel
/-- Cell 9 at j = 4133: u = 675 + 4133*1024 = 4232867, B = 2438131474, arrivals 182/182. -/
theorem cell9_arrivals :
    iter 182 2438131474 = 1 ∧ iter 182 21943183265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2438131474 ↔ P 21943183265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 105, value 389. -/
theorem cell9_meet : iter 105 2438131474 = iter 105 21943183265 := by
  decide +kernel
/-- Cell 10 at j = 4133: u = 163 + 4133*2048 = 8464547, B = 4875579154, arrivals 164/275. -/
theorem cell10_arrivals :
    iter 164 4875579154 = 1 ∧ iter 275 43880212385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4875579154 ↔ P 43880212385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4875579154 ≠ iter k 43880212385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4133: u = 1187 + 4133*4096 = 16929955, B = 9751654162, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9751654162 = 1 ∧ iter 176 87764887457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9751654162 ↔ P 87764887457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 78277799. -/
theorem cell11_meet : iter 45 9751654162 = iter 45 87764887457 := by
  decide +kernel
/-- Cell 12 at j = 4133: u = 7331 + 4133*8192 = 33864867, B = 19506163474, arrivals 196/185. -/
theorem cell12_arrivals :
    iter 196 19506163474 = 1 ∧ iter 185 175555471265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19506163474 ↔ P 175555471265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19506163474 ≠ iter k 175555471265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4133: u = 3235 + 4133*16384 = 67718307, B = 39005744914, arrivals 121/121. -/
theorem cell13_arrivals :
    iter 121 39005744914 = 1 ∧ iter 121 351051704225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39005744914 ↔ P 351051704225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 7836446. -/
theorem cell13_meet : iter 63 39005744914 = iter 63 351051704225 := by
  decide +kernel
/-- Cell 14 at j = 4133: u = 11427 + 4133*32768 = 135441571, B = 78014344978, arrivals 187/336. -/
theorem cell14_arrivals :
    iter 187 78014344978 = 1 ∧ iter 336 702129104801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78014344978 ↔ P 702129104801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78014344978 ≠ iter k 702129104801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4133: u = 27811 + 4133*131072 = 541748387, B = 312047070994, arrivals 132/181. -/
theorem cell16_arrivals :
    iter 132 312047070994 = 1 ∧ iter 181 2808423638945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312047070994 ↔ P 2808423638945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 312047070994 ≠ iter k 2808423638945 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4133: u = 224419 + 4133*262144 = 1083665571, B = 624191368978, arrivals 152/247. -/
theorem cell17_arrivals :
    iter 152 624191368978 = 1 ∧ iter 247 5617722320801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624191368978 ↔ P 5617722320801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 624191368978 ≠ iter k 5617722320801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4133: u = 93347 + 4133*524288 = 2166975651, B = 1248177975058, arrivals 134/221. -/
theorem cell18_arrivals :
    iter 134 1248177975058 = 1 ∧ iter 221 11233601775521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1248177975058 ↔ P 11233601775521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1248177975058 ≠ iter k 11233601775521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4133: u = 409824419 + 4133*452984832 = 1872596135075, B = 1078615373803282, arrivals 253/177. -/
theorem cell28_arrivals :
    iter 253 1078615373803282 = 1 ∧ iter 177 9707538364229537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078615373803282 ↔ P 9707538364229537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 1078615373803282 = iter 252 9707538364229537 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 4133: [0, 1, 2, 3, 10, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4761298 ≠ iter k 42851681 ∧
    iter k 9523090 ≠ iter k 85707809 ∧
    iter k 19048978 ≠ iter k 171440801 ∧
    iter k 38096146 ≠ iter k 342865313 ∧
    iter k 4875579154 ≠ iter k 43880212385 ∧
    iter k 19506163474 ≠ iter k 175555471265 ∧
    iter k 78014344978 ≠ iter k 702129104801 ∧
    iter k 312047070994 ≠ iter k 2808423638945 ∧
    iter k 624191368978 ≠ iter k 5617722320801 ∧
    iter k 1248177975058 ≠ iter k 11233601775521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4133

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3694.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3694, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3694 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3694.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3694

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










/-- Cell 0 at j = 3694: u = 0 + 3694*2 = 7388, B = 4255570, arrivals 176/73. -/
theorem cell0_arrivals :
    iter 176 4255570 = 1 ∧ iter 73 38300129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4255570 ↔ P 38300129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4255570 ≠ iter k 38300129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3694: u = 1 + 3694*4 = 14777, B = 8511634, arrivals 101/131. -/
theorem cell1_arrivals :
    iter 101 8511634 = 1 ∧ iter 131 76604705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8511634 ↔ P 76604705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8511634 = iter 130 76604705 := by
  decide +kernel
/-- Cell 2 at j = 3694: u = 7 + 3694*8 = 29559, B = 17026066, arrivals 159/102. -/
theorem cell2_arrivals :
    iter 159 17026066 = 1 ∧ iter 102 153234593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17026066 ↔ P 153234593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17026066 ≠ iter k 153234593 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3694: u = 11 + 3694*16 = 59115, B = 34050322, arrivals 103/87. -/
theorem cell3_arrivals :
    iter 103 34050322 = 1 ∧ iter 87 306452897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34050322 ↔ P 306452897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 34050322 = iter 102 306452897 := by
  decide +kernel
/-- Cell 4 at j = 3694: u = 19 + 3694*32 = 118227, B = 68098834, arrivals 104/96. -/
theorem cell4_arrivals :
    iter 104 68098834 = 1 ∧ iter 96 612889505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68098834 ↔ P 612889505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 103, value 2. -/
theorem cell4_meet : iter 103 68098834 = iter 103 612889505 := by
  decide +kernel
/-- Cell 5 at j = 3694: u = 3 + 3694*64 = 236419, B = 136177426, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 136177426 = 1 ∧ iter 108 1225596833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136177426 ↔ P 1225596833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 15546512. -/
theorem cell5_meet : iter 38 136177426 = iter 38 1225596833 := by
  decide +kernel
/-- Cell 6 at j = 3694: u = 99 + 3694*128 = 472931, B = 272408338, arrivals 228/109. -/
theorem cell6_arrivals :
    iter 228 272408338 = 1 ∧ iter 109 2451675041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272408338 ↔ P 2451675041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 272408338 ≠ iter k 2451675041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3694: u = 35 + 3694*256 = 945699, B = 544722706, arrivals 183/99. -/
theorem cell7_arrivals :
    iter 183 544722706 = 1 ∧ iter 99 4902504353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544722706 ↔ P 4902504353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 182, value 2. -/
theorem cell7_meet : iter 182 544722706 = iter 182 4902504353 := by
  decide +kernel
/-- Cell 8 at j = 3694: u = 419 + 3694*512 = 1891747, B = 1089646354, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1089646354 = 1 ∧ iter 146 9806817185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089646354 ↔ P 9806817185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 122723633. -/
theorem cell8_meet : iter 19 1089646354 = iter 19 9806817185 := by
  decide +kernel
/-- Cell 9 at j = 3694: u = 675 + 3694*1024 = 3783331, B = 2179198738, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 2179198738 = 1 ∧ iter 166 19612788641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2179198738 ↔ P 19612788641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 9707213. -/
theorem cell9_meet : iter 30 2179198738 = iter 30 19612788641 := by
  decide +kernel
/-- Cell 10 at j = 3694: u = 163 + 3694*2048 = 7565475, B = 4357713682, arrivals 186/162. -/
theorem cell10_arrivals :
    iter 186 4357713682 = 1 ∧ iter 162 39219423137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4357713682 ↔ P 39219423137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4357713682 = iter 185 39219423137 := by
  decide +kernel
/-- Cell 11 at j = 3694: u = 1187 + 3694*4096 = 15131811, B = 8715923218, arrivals 168/187. -/
theorem cell11_arrivals :
    iter 168 8715923218 = 1 ∧ iter 187 78443308961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8715923218 ↔ P 78443308961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8715923218 ≠ iter k 78443308961 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3694: u = 7331 + 3694*8192 = 30268579, B = 17434701586, arrivals 169/164. -/
theorem cell12_arrivals :
    iter 169 17434701586 = 1 ∧ iter 164 156912314273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17434701586 ↔ P 156912314273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17434701586 ≠ iter k 156912314273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3694: u = 3235 + 3694*16384 = 60525731, B = 34862821138, arrivals 235/189. -/
theorem cell13_arrivals :
    iter 235 34862821138 = 1 ∧ iter 189 313765390241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34862821138 ↔ P 313765390241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 34862821138 = iter 234 313765390241 := by
  decide +kernel
/-- Cell 14 at j = 3694: u = 11427 + 3694*32768 = 121056419, B = 69728497426, arrivals 171/217. -/
theorem cell14_arrivals :
    iter 171 69728497426 = 1 ∧ iter 217 627556476833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69728497426 ↔ P 627556476833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 69728497426 = iter 216 627556476833 := by
  decide +kernel
/-- Cell 16 at j = 3694: u = 27811 + 3694*131072 = 484207779, B = 278903680786, arrivals 238/192. -/
theorem cell16_arrivals :
    iter 238 278903680786 = 1 ∧ iter 192 2510133127073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278903680786 ↔ P 2510133127073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 237, value 2. -/
theorem cell16_meet : iter 237 278903680786 = iter 237 2510133127073 := by
  decide +kernel
/-- Cell 17 at j = 3694: u = 224419 + 3694*262144 = 968584355, B = 557904588562, arrivals 174/342. -/
theorem cell17_arrivals :
    iter 174 557904588562 = 1 ∧ iter 342 5021141297057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557904588562 ↔ P 5021141297057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 341, value 2. -/
theorem cell17_meet : iter 341 557904588562 = iter 341 5021141297057 := by
  decide +kernel
/-- Cell 18 at j = 3694: u = 93347 + 3694*524288 = 1936813219, B = 1115604414226, arrivals 121/251. -/
theorem cell18_arrivals :
    iter 121 1115604414226 = 1 ∧ iter 251 10040439728033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115604414226 ↔ P 10040439728033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1115604414226 = iter 250 10040439728033 := by
  decide +kernel
/-- Cell 28 at j = 3694: u = 409824419 + 3694*452984832 = 1673735793827, B = 964071817244434, arrivals 210/199. -/
theorem cell28_arrivals :
    iter 210 964071817244434 = 1 ∧ iter 199 8676646355199905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964071817244434 ↔ P 8676646355199905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 964071817244434 ≠ iter k 8676646355199905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3694: [0, 2, 6, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4255570 ≠ iter k 38300129 ∧
    iter k 17026066 ≠ iter k 153234593 ∧
    iter k 272408338 ≠ iter k 2451675041 ∧
    iter k 8715923218 ≠ iter k 78443308961 ∧
    iter k 17434701586 ≠ iter k 156912314273 ∧
    iter k 964071817244434 ≠ iter k 8676646355199905 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3694

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2890.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2890, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2890 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2890.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2890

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










/-- Cell 0 at j = 2890: u = 0 + 2890*2 = 5780, B = 3329362, arrivals 117/136. -/
theorem cell0_arrivals :
    iter 117 3329362 = 1 ∧ iter 136 29964257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3329362 ↔ P 29964257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3329362 ≠ iter k 29964257 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2890: u = 1 + 2890*4 = 11561, B = 6659218, arrivals 94/94. -/
theorem cell1_arrivals :
    iter 94 6659218 = 1 ∧ iter 94 59932961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6659218 ↔ P 59932961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 1073. -/
theorem cell1_meet : iter 76 6659218 = iter 76 59932961 := by
  decide +kernel
/-- Cell 2 at j = 2890: u = 7 + 2890*8 = 23127, B = 13321234, arrivals 92/100. -/
theorem cell2_arrivals :
    iter 92 13321234 = 1 ∧ iter 100 119891105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13321234 ↔ P 119891105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 13321234 = iter 99 119891105 := by
  decide +kernel
/-- Cell 3 at j = 2890: u = 11 + 2890*16 = 46251, B = 26640658, arrivals 112/131. -/
theorem cell3_arrivals :
    iter 112 26640658 = 1 ∧ iter 131 239765921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26640658 ↔ P 239765921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26640658 ≠ iter k 239765921 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2890: u = 19 + 2890*32 = 92499, B = 53279506, arrivals 113/186. -/
theorem cell4_arrivals :
    iter 113 53279506 = 1 ∧ iter 186 479515553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53279506 ↔ P 479515553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53279506 ≠ iter k 479515553 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2890: u = 3 + 2890*64 = 184963, B = 106538770, arrivals 141/187. -/
theorem cell5_arrivals :
    iter 141 106538770 = 1 ∧ iter 187 958848929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106538770 ↔ P 958848929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 106538770 = iter 186 958848929 := by
  decide +kernel
/-- Cell 6 at j = 2890: u = 99 + 2890*128 = 370019, B = 213131026, arrivals 180/104. -/
theorem cell6_arrivals :
    iter 180 213131026 = 1 ∧ iter 104 1918179233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213131026 ↔ P 1918179233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 213131026 = iter 179 1918179233 := by
  decide +kernel
/-- Cell 7 at j = 2890: u = 35 + 2890*256 = 739875, B = 426168082, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 426168082 = 1 ∧ iter 189 3835512737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426168082 ↔ P 3835512737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 123, value 47. -/
theorem cell7_meet : iter 123 426168082 = iter 123 3835512737 := by
  decide +kernel
/-- Cell 8 at j = 2890: u = 419 + 2890*512 = 1480099, B = 852537106, arrivals 255/217. -/
theorem cell8_arrivals :
    iter 255 852537106 = 1 ∧ iter 217 7672833953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852537106 ↔ P 7672833953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 254, value 2. -/
theorem cell8_meet : iter 254 852537106 = iter 254 7672833953 := by
  decide +kernel
/-- Cell 9 at j = 2890: u = 675 + 2890*1024 = 2960035, B = 1704980242, arrivals 191/191. -/
theorem cell9_arrivals :
    iter 191 1704980242 = 1 ∧ iter 191 15344822177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1704980242 ↔ P 15344822177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 78, value 205760. -/
theorem cell9_meet : iter 78 1704980242 = iter 78 15344822177 := by
  decide +kernel
/-- Cell 10 at j = 2890: u = 163 + 2890*2048 = 5918883, B = 3409276690, arrivals 192/103. -/
theorem cell10_arrivals :
    iter 192 3409276690 = 1 ∧ iter 103 30683490209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3409276690 ↔ P 30683490209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3409276690 ≠ iter k 30683490209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2890: u = 1187 + 2890*4096 = 11838627, B = 6819049234, arrivals 120/193. -/
theorem cell11_arrivals :
    iter 120 6819049234 = 1 ∧ iter 193 61371443105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6819049234 ↔ P 61371443105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6819049234 ≠ iter k 61371443105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2890: u = 7331 + 2890*8192 = 23682211, B = 13640953618, arrivals 110/194. -/
theorem cell12_arrivals :
    iter 110 13640953618 = 1 ∧ iter 194 122768582561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13640953618 ↔ P 122768582561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 13640953618 = iter 193 122768582561 := by
  decide +kernel
/-- Cell 13 at j = 2890: u = 3235 + 2890*16384 = 47352995, B = 27275325202, arrivals 138/138. -/
theorem cell13_arrivals :
    iter 138 27275325202 = 1 ∧ iter 138 245477926817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27275325202 ↔ P 245477926817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 76, value 487640. -/
theorem cell13_meet : iter 76 27275325202 = iter 76 245477926817 := by
  decide +kernel
/-- Cell 14 at j = 2890: u = 11427 + 2890*32768 = 94710947, B = 54553505554, arrivals 215/196. -/
theorem cell14_arrivals :
    iter 215 54553505554 = 1 ∧ iter 196 490981549985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54553505554 ↔ P 490981549985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54553505554 ≠ iter k 490981549985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2890: u = 27811 + 2890*131072 = 378825891, B = 218203713298, arrivals 141/198. -/
theorem cell16_arrivals :
    iter 141 218203713298 = 1 ∧ iter 198 1963833419681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218203713298 ↔ P 1963833419681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 218203713298 ≠ iter k 1963833419681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2890: u = 224419 + 2890*262144 = 757820579, B = 436504653586, arrivals 199/161. -/
theorem cell17_arrivals :
    iter 199 436504653586 = 1 ∧ iter 161 3928541882273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436504653586 ↔ P 3928541882273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 436504653586 = iter 198 3928541882273 := by
  decide +kernel
/-- Cell 18 at j = 2890: u = 93347 + 2890*524288 = 1515285667, B = 872804544274, arrivals 143/181. -/
theorem cell18_arrivals :
    iter 143 872804544274 = 1 ∧ iter 181 7855240898465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872804544274 ↔ P 7855240898465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 872804544274 = iter 180 7855240898465 := by
  decide +kernel
/-- Cell 28 at j = 2890: u = 409824419 + 2890*452984832 = 1309535988899, B = 754292729605906, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 754292729605906 = 1 ∧ iter 186 6788634566453153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754292729605906 ↔ P 6788634566453153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 26608034027. -/
theorem cell28_meet : iter 56 754292729605906 = iter 56 6788634566453153 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2890: [0, 3, 4, 10, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3329362 ≠ iter k 29964257 ∧
    iter k 26640658 ≠ iter k 239765921 ∧
    iter k 53279506 ≠ iter k 479515553 ∧
    iter k 3409276690 ≠ iter k 30683490209 ∧
    iter k 6819049234 ≠ iter k 61371443105 ∧
    iter k 54553505554 ≠ iter k 490981549985 ∧
    iter k 218203713298 ≠ iter k 1963833419681 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2890

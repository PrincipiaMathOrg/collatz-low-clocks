set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1538.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1538, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1538 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1538.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1538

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










/-- Cell 0 at j = 1538: u = 0 + 1538*2 = 3076, B = 1771858, arrivals 143/143. -/
theorem cell0_arrivals :
    iter 143 1771858 = 1 ∧ iter 143 15946721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1771858 ↔ P 15946721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 33716. -/
theorem cell0_meet : iter 39 1771858 = iter 39 15946721 := by
  decide +kernel
/-- Cell 1 at j = 1538: u = 1 + 1538*4 = 6153, B = 3544210, arrivals 68/152. -/
theorem cell1_arrivals :
    iter 68 3544210 = 1 ∧ iter 152 31897889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3544210 ↔ P 31897889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 151, value 2. -/
theorem cell1_meet : iter 151 3544210 = iter 151 31897889 := by
  decide +kernel
/-- Cell 2 at j = 1538: u = 7 + 1538*8 = 12311, B = 7091218, arrivals 83/172. -/
theorem cell2_arrivals :
    iter 83 7091218 = 1 ∧ iter 172 63820961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7091218 ↔ P 63820961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7091218 ≠ iter k 63820961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1538: u = 11 + 1538*16 = 24619, B = 14180626, arrivals 173/173. -/
theorem cell3_arrivals :
    iter 173 14180626 = 1 ∧ iter 173 127625633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14180626 ↔ P 127625633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 92, value 686. -/
theorem cell3_meet : iter 92 14180626 = iter 92 127625633 := by
  decide +kernel
/-- Cell 4 at j = 1538: u = 19 + 1538*32 = 49235, B = 28359442, arrivals 101/101. -/
theorem cell4_arrivals :
    iter 101 28359442 = 1 ∧ iter 101 255234977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28359442 ↔ P 255234977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 22484. -/
theorem cell4_meet : iter 42 28359442 = iter 42 255234977 := by
  decide +kernel
/-- Cell 5 at j = 1538: u = 3 + 1538*64 = 98435, B = 56698642, arrivals 148/194. -/
theorem cell5_arrivals :
    iter 148 56698642 = 1 ∧ iter 194 510287777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56698642 ↔ P 510287777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 193, value 2. -/
theorem cell5_meet : iter 193 56698642 = iter 193 510287777 := by
  decide +kernel
/-- Cell 6 at j = 1538: u = 99 + 1538*128 = 196963, B = 113450770, arrivals 111/214. -/
theorem cell6_arrivals :
    iter 111 113450770 = 1 ∧ iter 214 1021056929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113450770 ↔ P 1021056929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 113450770 ≠ iter k 1021056929 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1538: u = 35 + 1538*256 = 393763, B = 226807570, arrivals 234/158. -/
theorem cell7_arrivals :
    iter 234 226807570 = 1 ∧ iter 158 2041268129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226807570 ↔ P 2041268129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 233, value 2. -/
theorem cell7_meet : iter 233 226807570 = iter 233 2041268129 := by
  decide +kernel
/-- Cell 8 at j = 1538: u = 419 + 1538*512 = 787875, B = 453816082, arrivals 151/178. -/
theorem cell8_arrivals :
    iter 151 453816082 = 1 ∧ iter 178 4084344737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453816082 ↔ P 4084344737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 453816082 ≠ iter k 4084344737 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1538: u = 675 + 1538*1024 = 1575587, B = 907538194, arrivals 217/217. -/
theorem cell9_arrivals :
    iter 217 907538194 = 1 ∧ iter 217 8167843745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907538194 ↔ P 8167843745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 20465750. -/
theorem cell9_meet : iter 34 907538194 = iter 34 8167843745 := by
  decide +kernel
/-- Cell 10 at j = 1538: u = 163 + 1538*2048 = 3149987, B = 1814392594, arrivals 199/199. -/
theorem cell10_arrivals :
    iter 199 1814392594 = 1 ∧ iter 199 16329533345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1814392594 ↔ P 16329533345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 91, value 19487. -/
theorem cell10_meet : iter 91 1814392594 = iter 91 16329533345 := by
  decide +kernel
/-- Cell 11 at j = 1538: u = 1187 + 1538*4096 = 6300835, B = 3629281042, arrivals 124/238. -/
theorem cell11_arrivals :
    iter 124 3629281042 = 1 ∧ iter 238 32663529377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3629281042 ↔ P 32663529377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 237, value 2. -/
theorem cell11_meet : iter 237 3629281042 = iter 237 32663529377 := by
  decide +kernel
/-- Cell 12 at j = 1538: u = 7331 + 1538*8192 = 12606627, B = 7261417234, arrivals 93/93. -/
theorem cell12_arrivals :
    iter 93 7261417234 = 1 ∧ iter 93 65352755105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7261417234 ↔ P 65352755105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 38, value 10234442. -/
theorem cell12_meet : iter 38 7261417234 = iter 38 65352755105 := by
  decide +kernel
/-- Cell 13 at j = 1538: u = 3235 + 1538*16384 = 25201827, B = 14516252434, arrivals 99/156. -/
theorem cell13_arrivals :
    iter 99 14516252434 = 1 ∧ iter 156 130646271905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14516252434 ↔ P 130646271905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14516252434 ≠ iter k 130646271905 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1538: u = 11427 + 1538*32768 = 50408611, B = 29035360018, arrivals 119/119. -/
theorem cell14_arrivals :
    iter 119 29035360018 = 1 ∧ iter 119 261318240161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29035360018 ↔ P 261318240161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 65, value 162038. -/
theorem cell14_meet : iter 65 29035360018 = iter 65 261318240161 := by
  decide +kernel
/-- Cell 16 at j = 1538: u = 27811 + 1538*131072 = 201616547, B = 116131131154, arrivals 178/178. -/
theorem cell16_arrivals :
    iter 178 116131131154 = 1 ∧ iter 178 1045180180385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116131131154 ↔ P 1045180180385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 172434872. -/
theorem cell16_meet : iter 30 116131131154 = iter 30 1045180180385 := by
  decide +kernel
/-- Cell 17 at j = 1538: u = 224419 + 1538*262144 = 403401891, B = 232359489298, arrivals 179/225. -/
theorem cell17_arrivals :
    iter 179 232359489298 = 1 ∧ iter 225 2091235403681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232359489298 ↔ P 2091235403681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 224, value 2. -/
theorem cell17_meet : iter 224 232359489298 = iter 224 2091235403681 := by
  decide +kernel
/-- Cell 18 at j = 1538: u = 93347 + 1538*524288 = 806448291, B = 464514215698, arrivals 131/253. -/
theorem cell18_arrivals :
    iter 131 464514215698 = 1 ∧ iter 253 4180627941281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464514215698 ↔ P 4180627941281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 252, value 2. -/
theorem cell18_meet : iter 252 464514215698 = iter 252 4180627941281 := by
  decide +kernel
/-- Cell 28 at j = 1538: u = 409824419 + 1538*452984832 = 697100496035, B = 401529885716242, arrivals 231/296. -/
theorem cell28_arrivals :
    iter 231 401529885716242 = 1 ∧ iter 296 3613768971446177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401529885716242 ↔ P 3613768971446177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 401529885716242 ≠ iter k 3613768971446177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1538: [2, 6, 8, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7091218 ≠ iter k 63820961 ∧
    iter k 113450770 ≠ iter k 1021056929 ∧
    iter k 453816082 ≠ iter k 4084344737 ∧
    iter k 14516252434 ≠ iter k 130646271905 ∧
    iter k 401529885716242 ≠ iter k 3613768971446177 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1538

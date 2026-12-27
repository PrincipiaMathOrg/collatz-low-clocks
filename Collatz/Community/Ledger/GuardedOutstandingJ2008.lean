set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2008.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2008, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2008 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2008.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2008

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










/-- Cell 0 at j = 2008: u = 0 + 2008*2 = 4016, B = 2313298, arrivals 164/107. -/
theorem cell0_arrivals :
    iter 164 2313298 = 1 ∧ iter 107 20819681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2313298 ↔ P 20819681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2313298 ≠ iter k 20819681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2008: u = 1 + 2008*4 = 8033, B = 4627090, arrivals 92/62. -/
theorem cell1_arrivals :
    iter 92 4627090 = 1 ∧ iter 62 41643809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4627090 ↔ P 41643809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 91, value 2. -/
theorem cell1_meet : iter 91 4627090 = iter 91 41643809 := by
  decide +kernel
/-- Cell 2 at j = 2008: u = 7 + 2008*8 = 16071, B = 9256978, arrivals 128/93. -/
theorem cell2_arrivals :
    iter 128 9256978 = 1 ∧ iter 93 83312801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9256978 ↔ P 83312801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9256978 ≠ iter k 83312801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2008: u = 11 + 2008*16 = 32139, B = 18512146, arrivals 94/94. -/
theorem cell3_arrivals :
    iter 94 18512146 = 1 ∧ iter 94 166609313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18512146 ↔ P 166609313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 939296. -/
theorem cell3_meet : iter 36 18512146 = iter 36 166609313 := by
  decide +kernel
/-- Cell 4 at j = 2008: u = 19 + 2008*32 = 64275, B = 37022482, arrivals 149/141. -/
theorem cell4_arrivals :
    iter 149 37022482 = 1 ∧ iter 141 333202337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37022482 ↔ P 333202337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 148, value 2. -/
theorem cell4_meet : iter 148 37022482 = iter 148 333202337 := by
  decide +kernel
/-- Cell 5 at j = 2008: u = 3 + 2008*64 = 128515, B = 74024722, arrivals 215/112. -/
theorem cell5_arrivals :
    iter 215 74024722 = 1 ∧ iter 112 666222497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74024722 ↔ P 666222497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 74024722 ≠ iter k 666222497 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2008: u = 99 + 2008*128 = 257123, B = 148102930, arrivals 75/170. -/
theorem cell6_arrivals :
    iter 75 148102930 = 1 ∧ iter 170 1332926369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148102930 ↔ P 1332926369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 148102930 ≠ iter k 1332926369 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2008: u = 35 + 2008*256 = 514083, B = 296111890, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 296111890 = 1 ∧ iter 160 2665007009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296111890 ↔ P 2665007009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29644625. -/
theorem cell7_meet : iter 16 296111890 = iter 16 2665007009 := by
  decide +kernel
/-- Cell 8 at j = 2008: u = 419 + 2008*512 = 1028515, B = 592424722, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 592424722 = 1 ∧ iter 99 5331822497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592424722 ↔ P 5331822497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 44482025. -/
theorem cell8_meet : iter 18 592424722 = iter 18 5331822497 := by
  decide +kernel
/-- Cell 9 at j = 2008: u = 675 + 2008*1024 = 2056867, B = 1184755474, arrivals 162/162. -/
theorem cell9_arrivals :
    iter 162 1184755474 = 1 ∧ iter 162 10662799265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184755474 ↔ P 10662799265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 14073275. -/
theorem cell9_meet : iter 27 1184755474 = iter 27 10662799265 := by
  decide +kernel
/-- Cell 10 at j = 2008: u = 163 + 2008*2048 = 4112547, B = 2368827154, arrivals 71/174. -/
theorem cell10_arrivals :
    iter 71 2368827154 = 1 ∧ iter 174 21319444385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2368827154 ↔ P 21319444385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2368827154 ≠ iter k 21319444385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2008: u = 1187 + 2008*4096 = 8225955, B = 4738150162, arrivals 164/164. -/
theorem cell11_arrivals :
    iter 164 4738150162 = 1 ∧ iter 164 42643351457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4738150162 ↔ P 42643351457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 109, value 3827. -/
theorem cell11_meet : iter 109 4738150162 = iter 109 42643351457 := by
  decide +kernel
/-- Cell 12 at j = 2008: u = 7331 + 2008*8192 = 16456867, B = 9479155474, arrivals 119/165. -/
theorem cell12_arrivals :
    iter 119 9479155474 = 1 ∧ iter 165 85312399265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9479155474 ↔ P 85312399265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 9479155474 = iter 164 85312399265 := by
  decide +kernel
/-- Cell 13 at j = 2008: u = 3235 + 2008*16384 = 32902307, B = 18951728914, arrivals 134/223. -/
theorem cell13_arrivals :
    iter 134 18951728914 = 1 ∧ iter 223 170565560225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18951728914 ↔ P 170565560225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18951728914 ≠ iter k 170565560225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2008: u = 11427 + 2008*32768 = 65809571, B = 37906312978, arrivals 159/167. -/
theorem cell14_arrivals :
    iter 159 37906312978 = 1 ∧ iter 167 341156816801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37906312978 ↔ P 341156816801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 37906312978 = iter 166 341156816801 := by
  decide +kernel
/-- Cell 16 at j = 2008: u = 27811 + 2008*131072 = 263220387, B = 151614942994, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 151614942994 = 1 ∧ iter 169 1364534486945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151614942994 ↔ P 1364534486945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 67, value 1903763. -/
theorem cell16_meet : iter 67 151614942994 = iter 67 1364534486945 := by
  decide +kernel
/-- Cell 17 at j = 2008: u = 224419 + 2008*262144 = 526609571, B = 303327112978, arrivals 208/138. -/
theorem cell17_arrivals :
    iter 208 303327112978 = 1 ∧ iter 138 2729944016801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303327112978 ↔ P 2729944016801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 303327112978 = iter 207 2729944016801 := by
  decide +kernel
/-- Cell 18 at j = 2008: u = 93347 + 2008*524288 = 1052863651, B = 606449463058, arrivals 109/109. -/
theorem cell18_arrivals :
    iter 109 606449463058 = 1 ∧ iter 109 5458045167521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606449463058 ↔ P 5458045167521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 82, value 6275. -/
theorem cell18_meet : iter 82 606449463058 = iter 82 5458045167521 := by
  decide +kernel
/-- Cell 28 at j = 2008: u = 409824419 + 2008*452984832 = 910003367075, B = 524161939435282, arrivals 168/168. -/
theorem cell28_arrivals :
    iter 168 524161939435282 = 1 ∧ iter 168 4717457454917537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524161939435282 ↔ P 4717457454917537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 184692066698. -/
theorem cell28_meet : iter 40 524161939435282 = iter 40 4717457454917537 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2008: [0, 2, 5, 6, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2313298 ≠ iter k 20819681 ∧
    iter k 9256978 ≠ iter k 83312801 ∧
    iter k 74024722 ≠ iter k 666222497 ∧
    iter k 148102930 ≠ iter k 1332926369 ∧
    iter k 2368827154 ≠ iter k 21319444385 ∧
    iter k 18951728914 ≠ iter k 170565560225 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2008

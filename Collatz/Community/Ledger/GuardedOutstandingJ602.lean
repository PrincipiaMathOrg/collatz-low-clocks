set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 602.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 602, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 602 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 602.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ602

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










/-- Cell 0 at j = 602: u = 0 + 602*2 = 1204, B = 693586, arrivals 91/105. -/
theorem cell0_arrivals :
    iter 91 693586 = 1 ∧ iter 105 6242273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693586 ↔ P 6242273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 104, value 2. -/
theorem cell0_meet : iter 104 693586 = iter 104 6242273 := by
  decide +kernel
/-- Cell 1 at j = 602: u = 1 + 602*4 = 2409, B = 1387666, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 1387666 = 1 ∧ iter 92 12488993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1387666 ↔ P 12488993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 4178. -/
theorem cell1_meet : iter 48 1387666 = iter 48 12488993 := by
  decide +kernel
/-- Cell 2 at j = 602: u = 7 + 602*8 = 4823, B = 2778130, arrivals 112/139. -/
theorem cell2_arrivals :
    iter 112 2778130 = 1 ∧ iter 139 25003169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2778130 ↔ P 25003169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2778130 ≠ iter k 25003169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 602: u = 11 + 602*16 = 9643, B = 5554450, arrivals 140/94. -/
theorem cell3_arrivals :
    iter 140 5554450 = 1 ∧ iter 94 49990049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5554450 ↔ P 49990049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 139, value 2. -/
theorem cell3_meet : iter 139 5554450 = iter 139 49990049 := by
  decide +kernel
/-- Cell 4 at j = 602: u = 19 + 602*32 = 19283, B = 11107090, arrivals 109/198. -/
theorem cell4_arrivals :
    iter 109 11107090 = 1 ∧ iter 198 99963809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11107090 ↔ P 99963809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11107090 ≠ iter k 99963809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 602: u = 3 + 602*64 = 38531, B = 22193938, arrivals 199/126. -/
theorem cell5_arrivals :
    iter 199 22193938 = 1 ∧ iter 126 199745441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22193938 ↔ P 199745441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 22193938 ≠ iter k 199745441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 602: u = 99 + 602*128 = 77155, B = 44441362, arrivals 97/97. -/
theorem cell6_arrivals :
    iter 97 44441362 = 1 ∧ iter 97 399972257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44441362 ↔ P 399972257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 73, value 236. -/
theorem cell6_meet : iter 73 44441362 = iter 73 399972257 := by
  decide +kernel
/-- Cell 7 at j = 602: u = 35 + 602*256 = 154147, B = 88788754, arrivals 239/136. -/
theorem cell7_arrivals :
    iter 239 88788754 = 1 ∧ iter 136 799098785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88788754 ↔ P 799098785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 88788754 ≠ iter k 799098785 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 602: u = 419 + 602*512 = 308643, B = 177778450, arrivals 183/183. -/
theorem cell8_arrivals :
    iter 183 177778450 = 1 ∧ iter 183 1600006049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177778450 ↔ P 1600006049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 101364716. -/
theorem cell8_meet : iter 23 177778450 = iter 23 1600006049 := by
  decide +kernel
/-- Cell 9 at j = 602: u = 675 + 602*1024 = 617123, B = 355462930, arrivals 119/138. -/
theorem cell9_arrivals :
    iter 119 355462930 = 1 ∧ iter 138 3199166369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355462930 ↔ P 3199166369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 355462930 ≠ iter k 3199166369 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 602: u = 163 + 602*2048 = 1233059, B = 710242066, arrivals 131/74. -/
theorem cell10_arrivals :
    iter 131 710242066 = 1 ∧ iter 74 6392178593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710242066 ↔ P 6392178593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 710242066 ≠ iter k 6392178593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 602: u = 1187 + 602*4096 = 2466979, B = 1420979986, arrivals 170/148. -/
theorem cell11_arrivals :
    iter 170 1420979986 = 1 ∧ iter 148 12788819873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1420979986 ↔ P 12788819873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 1420979986 = iter 169 12788819873 := by
  decide +kernel
/-- Cell 12 at j = 602: u = 7331 + 602*8192 = 4938915, B = 2844815122, arrivals 160/117. -/
theorem cell12_arrivals :
    iter 160 2844815122 = 1 ∧ iter 117 25603336097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2844815122 ↔ P 25603336097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2844815122 ≠ iter k 25603336097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 602: u = 3235 + 602*16384 = 9866403, B = 5683048210, arrivals 207/234. -/
theorem cell13_arrivals :
    iter 207 5683048210 = 1 ∧ iter 234 51147433889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5683048210 ↔ P 51147433889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5683048210 ≠ iter k 51147433889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 602: u = 11427 + 602*32768 = 19737763, B = 11368951570, arrivals 143/151. -/
theorem cell14_arrivals :
    iter 143 11368951570 = 1 ∧ iter 151 102320564129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11368951570 ↔ P 102320564129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 11368951570 = iter 150 102320564129 := by
  decide +kernel
/-- Cell 16 at j = 602: u = 27811 + 602*131072 = 78933155, B = 45465497362, arrivals 110/218. -/
theorem cell16_arrivals :
    iter 110 45465497362 = 1 ∧ iter 218 409189476257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45465497362 ↔ P 409189476257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 217, value 2. -/
theorem cell16_meet : iter 217 45465497362 = iter 217 409189476257 := by
  decide +kernel
/-- Cell 17 at j = 602: u = 224419 + 602*262144 = 158035107, B = 91028221714, arrivals 138/222. -/
theorem cell17_arrivals :
    iter 138 91028221714 = 1 ∧ iter 222 819253995425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91028221714 ↔ P 819253995425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 91028221714 = iter 221 819253995425 := by
  decide +kernel
/-- Cell 18 at j = 602: u = 93347 + 602*524288 = 315714723, B = 181851680530, arrivals 123/212. -/
theorem cell18_arrivals :
    iter 123 181851680530 = 1 ∧ iter 212 1636665124769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181851680530 ↔ P 1636665124769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 181851680530 ≠ iter k 1636665124769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 602: u = 409824419 + 602*452984832 = 273106693283, B = 157309455331090, arrivals 217/198. -/
theorem cell28_arrivals :
    iter 217 157309455331090 = 1 ∧ iter 198 1415785097979809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157309455331090 ↔ P 1415785097979809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 157309455331090 ≠ iter k 1415785097979809 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 602: [2, 4, 5, 7, 9, 10, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2778130 ≠ iter k 25003169 ∧
    iter k 11107090 ≠ iter k 99963809 ∧
    iter k 22193938 ≠ iter k 199745441 ∧
    iter k 88788754 ≠ iter k 799098785 ∧
    iter k 355462930 ≠ iter k 3199166369 ∧
    iter k 710242066 ≠ iter k 6392178593 ∧
    iter k 2844815122 ≠ iter k 25603336097 ∧
    iter k 5683048210 ≠ iter k 51147433889 ∧
    iter k 181851680530 ≠ iter k 1636665124769 ∧
    iter k 157309455331090 ≠ iter k 1415785097979809 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ602

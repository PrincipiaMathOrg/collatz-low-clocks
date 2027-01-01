set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2056.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2056, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2056 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2056.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2056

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










/-- Cell 0 at j = 2056: u = 0 + 2056*2 = 4112, B = 2368594, arrivals 83/118. -/
theorem cell0_arrivals :
    iter 83 2368594 = 1 ∧ iter 118 21317345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2368594 ↔ P 21317345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2368594 ≠ iter k 21317345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2056: u = 1 + 2056*4 = 8225, B = 4737682, arrivals 127/135. -/
theorem cell1_arrivals :
    iter 127 4737682 = 1 ∧ iter 135 42639137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4737682 ↔ P 42639137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 4737682 = iter 134 42639137 := by
  decide +kernel
/-- Cell 2 at j = 2056: u = 7 + 2056*8 = 16455, B = 9478162, arrivals 136/120. -/
theorem cell2_arrivals :
    iter 136 9478162 = 1 ∧ iter 120 85303457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9478162 ↔ P 85303457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 9478162 = iter 135 85303457 := by
  decide +kernel
/-- Cell 3 at j = 2056: u = 11 + 2056*16 = 32907, B = 18954514, arrivals 102/118. -/
theorem cell3_arrivals :
    iter 102 18954514 = 1 ∧ iter 118 170590625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18954514 ↔ P 170590625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 117, value 2. -/
theorem cell3_meet : iter 117 18954514 = iter 117 170590625 := by
  decide +kernel
/-- Cell 4 at j = 2056: u = 19 + 2056*32 = 65811, B = 37907218, arrivals 222/103. -/
theorem cell4_arrivals :
    iter 222 37907218 = 1 ∧ iter 103 341164961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37907218 ↔ P 341164961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37907218 ≠ iter k 341164961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2056: u = 3 + 2056*64 = 131587, B = 75794194, arrivals 120/120. -/
theorem cell5_arrivals :
    iter 120 75794194 = 1 ∧ iter 120 682147745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75794194 ↔ P 682147745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 12154475. -/
theorem cell5_meet : iter 28 75794194 = iter 28 682147745 := by
  decide +kernel
/-- Cell 6 at j = 2056: u = 99 + 2056*128 = 263267, B = 151641874, arrivals 89/124. -/
theorem cell6_arrivals :
    iter 89 151641874 = 1 ∧ iter 124 1364776865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151641874 ↔ P 1364776865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 151641874 ≠ iter k 1364776865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2056: u = 35 + 2056*256 = 526371, B = 303189778, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 303189778 = 1 ∧ iter 152 2728708001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303189778 ↔ P 2728708001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30353213. -/
theorem cell7_meet : iter 16 303189778 = iter 16 2728708001 := by
  decide +kernel
/-- Cell 8 at j = 2056: u = 419 + 2056*512 = 1053091, B = 606580498, arrivals 91/91. -/
theorem cell8_arrivals :
    iter 91 606580498 = 1 ∧ iter 91 5459224481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606580498 ↔ P 5459224481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 45544907. -/
theorem cell8_meet : iter 18 606580498 = iter 18 5459224481 := by
  decide +kernel
/-- Cell 9 at j = 2056: u = 675 + 2056*1024 = 2106019, B = 1213067026, arrivals 154/154. -/
theorem cell9_arrivals :
    iter 154 1213067026 = 1 ∧ iter 154 10917603233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213067026 ↔ P 10917603233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 25617026. -/
theorem cell9_meet : iter 23 1213067026 = iter 23 10917603233 := by
  decide +kernel
/-- Cell 10 at j = 2056: u = 163 + 2056*2048 = 4210851, B = 2425450258, arrivals 128/266. -/
theorem cell10_arrivals :
    iter 128 2425450258 = 1 ∧ iter 266 21829052321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2425450258 ↔ P 21829052321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 265, value 2. -/
theorem cell10_meet : iter 265 2425450258 = iter 265 21829052321 := by
  decide +kernel
/-- Cell 11 at j = 2056: u = 1187 + 2056*4096 = 8422563, B = 4851396370, arrivals 137/194. -/
theorem cell11_arrivals :
    iter 137 4851396370 = 1 ∧ iter 194 43662567329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4851396370 ↔ P 43662567329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4851396370 ≠ iter k 43662567329 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2056: u = 7331 + 2056*8192 = 16850083, B = 9705647890, arrivals 130/222. -/
theorem cell12_arrivals :
    iter 130 9705647890 = 1 ∧ iter 222 87350831009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9705647890 ↔ P 87350831009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 221, value 2. -/
theorem cell12_meet : iter 221 9705647890 = iter 221 87350831009 := by
  decide +kernel
/-- Cell 13 at j = 2056: u = 3235 + 2056*16384 = 33688739, B = 19404713746, arrivals 96/204. -/
theorem cell13_arrivals :
    iter 96 19404713746 = 1 ∧ iter 204 174642423713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19404713746 ↔ P 174642423713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 203, value 2. -/
theorem cell13_meet : iter 203 19404713746 = iter 203 174642423713 := by
  decide +kernel
/-- Cell 14 at j = 2056: u = 11427 + 2056*32768 = 67382435, B = 38812282642, arrivals 167/113. -/
theorem cell14_arrivals :
    iter 167 38812282642 = 1 ∧ iter 113 349310543777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38812282642 ↔ P 349310543777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 38812282642 = iter 166 349310543777 := by
  decide +kernel
/-- Cell 16 at j = 2056: u = 27811 + 2056*131072 = 269511843, B = 155238821650, arrivals 99/169. -/
theorem cell16_arrivals :
    iter 99 155238821650 = 1 ∧ iter 169 1397149394849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155238821650 ↔ P 1397149394849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 2. -/
theorem cell16_meet : iter 168 155238821650 = iter 168 1397149394849 := by
  decide +kernel
/-- Cell 17 at j = 2056: u = 224419 + 2056*262144 = 539192483, B = 310574870290, arrivals 246/189. -/
theorem cell17_arrivals :
    iter 246 310574870290 = 1 ∧ iter 189 2795173832609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310574870290 ↔ P 2795173832609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 310574870290 ≠ iter k 2795173832609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2056: u = 93347 + 2056*524288 = 1078029475, B = 620944977682, arrivals 185/171. -/
theorem cell18_arrivals :
    iter 185 620944977682 = 1 ∧ iter 171 5588504799137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620944977682 ↔ P 5588504799137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 184, value 2. -/
theorem cell18_meet : iter 184 620944977682 = iter 184 5588504799137 := by
  decide +kernel
/-- Cell 28 at j = 2056: u = 409824419 + 2056*452984832 = 931746639011, B = 536686064070418, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 536686064070418 = 1 ∧ iter 222 4830174576633761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536686064070418 ↔ P 4830174576633761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 127, value 32493197. -/
theorem cell28_meet : iter 127 536686064070418 = iter 127 4830174576633761 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2056: [0, 4, 6, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2368594 ≠ iter k 21317345 ∧
    iter k 37907218 ≠ iter k 341164961 ∧
    iter k 151641874 ≠ iter k 1364776865 ∧
    iter k 4851396370 ≠ iter k 43662567329 ∧
    iter k 310574870290 ≠ iter k 2795173832609 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2056

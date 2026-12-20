set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 726.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 726, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 726 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 726.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ726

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










/-- Cell 0 at j = 726: u = 0 + 726*2 = 1452, B = 836434, arrivals 107/180. -/
theorem cell0_arrivals :
    iter 107 836434 = 1 ∧ iter 180 7527905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836434 ↔ P 7527905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 836434 ≠ iter k 7527905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 726: u = 1 + 726*4 = 2905, B = 1673362, arrivals 78/78. -/
theorem cell1_arrivals :
    iter 78 1673362 = 1 ∧ iter 78 15060257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1673362 ↔ P 15060257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 565400. -/
theorem cell1_meet : iter 19 1673362 = iter 19 15060257 := by
  decide +kernel
/-- Cell 2 at j = 726: u = 7 + 726*8 = 5815, B = 3349522, arrivals 106/163. -/
theorem cell2_arrivals :
    iter 106 3349522 = 1 ∧ iter 163 30145697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3349522 ↔ P 30145697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3349522 ≠ iter k 30145697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 726: u = 11 + 726*16 = 11627, B = 6697234, arrivals 91/129. -/
theorem cell3_arrivals :
    iter 91 6697234 = 1 ∧ iter 129 60275105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6697234 ↔ P 60275105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 2. -/
theorem cell3_meet : iter 128 6697234 = iter 128 60275105 := by
  decide +kernel
/-- Cell 4 at j = 726: u = 19 + 726*32 = 23251, B = 13392658, arrivals 111/95. -/
theorem cell4_arrivals :
    iter 111 13392658 = 1 ∧ iter 95 120533921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13392658 ↔ P 120533921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 13392658 = iter 110 120533921 := by
  decide +kernel
/-- Cell 5 at j = 726: u = 3 + 726*64 = 46467, B = 26765074, arrivals 109/128. -/
theorem cell5_arrivals :
    iter 109 26765074 = 1 ∧ iter 128 240885665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26765074 ↔ P 240885665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 26765074 ≠ iter k 240885665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 726: u = 99 + 726*128 = 93027, B = 53583634, arrivals 83/140. -/
theorem cell6_arrivals :
    iter 83 53583634 = 1 ∧ iter 140 482252705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53583634 ↔ P 482252705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 53583634 ≠ iter k 482252705 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 726: u = 35 + 726*256 = 185891, B = 107073298, arrivals 141/84. -/
theorem cell7_arrivals :
    iter 141 107073298 = 1 ∧ iter 84 963659681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107073298 ↔ P 963659681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 107073298 ≠ iter k 963659681 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 726: u = 419 + 726*512 = 372131, B = 214347538, arrivals 134/85. -/
theorem cell8_arrivals :
    iter 134 214347538 = 1 ∧ iter 85 1929127841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214347538 ↔ P 1929127841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 214347538 ≠ iter k 1929127841 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 726: u = 675 + 726*1024 = 744099, B = 428601106, arrivals 208/100. -/
theorem cell9_arrivals :
    iter 208 428601106 = 1 ∧ iter 100 3857409953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428601106 ↔ P 3857409953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 207, value 2. -/
theorem cell9_meet : iter 207 428601106 = iter 207 3857409953 := by
  decide +kernel
/-- Cell 10 at j = 726: u = 163 + 726*2048 = 1487011, B = 856518418, arrivals 114/190. -/
theorem cell10_arrivals :
    iter 114 856518418 = 1 ∧ iter 190 7708665761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856518418 ↔ P 7708665761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 189, value 2. -/
theorem cell10_meet : iter 189 856518418 = iter 189 7708665761 := by
  decide +kernel
/-- Cell 11 at j = 726: u = 1187 + 726*4096 = 2974883, B = 1713532690, arrivals 191/88. -/
theorem cell11_arrivals :
    iter 191 1713532690 = 1 ∧ iter 88 15421794209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1713532690 ↔ P 15421794209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1713532690 ≠ iter k 15421794209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 726: u = 7331 + 726*8192 = 5954723, B = 3429920530, arrivals 119/138. -/
theorem cell12_arrivals :
    iter 119 3429920530 = 1 ∧ iter 138 30869284769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3429920530 ↔ P 30869284769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3429920530 ≠ iter k 30869284769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 726: u = 3235 + 726*16384 = 11898019, B = 6853259026, arrivals 136/139. -/
theorem cell13_arrivals :
    iter 136 6853259026 = 1 ∧ iter 139 61679331233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6853259026 ↔ P 61679331233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6853259026 ≠ iter k 61679331233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 726: u = 11427 + 726*32768 = 23800995, B = 13709373202, arrivals 194/175. -/
theorem cell14_arrivals :
    iter 194 13709373202 = 1 ∧ iter 175 123384358817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13709373202 ↔ P 123384358817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13709373202 ≠ iter k 123384358817 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 726: u = 27811 + 726*131072 = 95186083, B = 54827183890, arrivals 123/139. -/
theorem cell16_arrivals :
    iter 123 54827183890 = 1 ∧ iter 139 493444655009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54827183890 ↔ P 493444655009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 138, value 2. -/
theorem cell16_meet : iter 138 54827183890 = iter 138 493444655009 := by
  decide +kernel
/-- Cell 17 at j = 726: u = 224419 + 726*262144 = 190540963, B = 109751594770, arrivals 140/143. -/
theorem cell17_arrivals :
    iter 140 109751594770 = 1 ∧ iter 143 987764352929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109751594770 ↔ P 987764352929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 109751594770 ≠ iter k 987764352929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 726: u = 93347 + 726*524288 = 380726435, B = 219298426642, arrivals 141/141. -/
theorem cell18_arrivals :
    iter 141 219298426642 = 1 ∧ iter 141 1973685839777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219298426642 ↔ P 1973685839777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 91892. -/
theorem cell18_meet : iter 83 219298426642 = iter 83 1973685839777 := by
  decide +kernel
/-- Cell 28 at j = 726: u = 409824419 + 726*452984832 = 329276812451, B = 189663443971858, arrivals 149/184. -/
theorem cell28_arrivals :
    iter 149 189663443971858 = 1 ∧ iter 184 1706970995746721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189663443971858 ↔ P 1706970995746721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 189663443971858 ≠ iter k 1706970995746721 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 726: [0, 2, 5, 6, 7, 8, 11, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 836434 ≠ iter k 7527905 ∧
    iter k 3349522 ≠ iter k 30145697 ∧
    iter k 26765074 ≠ iter k 240885665 ∧
    iter k 53583634 ≠ iter k 482252705 ∧
    iter k 107073298 ≠ iter k 963659681 ∧
    iter k 214347538 ≠ iter k 1929127841 ∧
    iter k 1713532690 ≠ iter k 15421794209 ∧
    iter k 3429920530 ≠ iter k 30869284769 ∧
    iter k 6853259026 ≠ iter k 61679331233 ∧
    iter k 13709373202 ≠ iter k 123384358817 ∧
    iter k 109751594770 ≠ iter k 987764352929 ∧
    iter k 189663443971858 ≠ iter k 1706970995746721 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ726

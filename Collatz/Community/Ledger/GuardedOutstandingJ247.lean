set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 247.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 247, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 247 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 247.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ247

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










/-- Cell 0 at j = 247: u = 0 + 247*2 = 494, B = 284626, arrivals 104/104. -/
theorem cell0_arrivals :
    iter 104 284626 = 1 ∧ iter 104 2561633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284626 ↔ P 2561633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 22, value 36065. -/
theorem cell0_meet : iter 22 284626 = iter 22 2561633 := by
  decide +kernel
/-- Cell 1 at j = 247: u = 1 + 247*4 = 989, B = 569746, arrivals 54/227. -/
theorem cell1_arrivals :
    iter 54 569746 = 1 ∧ iter 227 5127713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569746 ↔ P 5127713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 569746 ≠ iter k 5127713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 247: u = 7 + 247*8 = 1983, B = 1142290, arrivals 71/87. -/
theorem cell2_arrivals :
    iter 71 1142290 = 1 ∧ iter 87 10280609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1142290 ↔ P 10280609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 86, value 2. -/
theorem cell2_meet : iter 86 1142290 = iter 86 10280609 := by
  decide +kernel
/-- Cell 3 at j = 247: u = 11 + 247*16 = 3963, B = 2282770, arrivals 56/72. -/
theorem cell3_arrivals :
    iter 56 2282770 = 1 ∧ iter 72 20544929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2282770 ↔ P 20544929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 2. -/
theorem cell3_meet : iter 71 2282770 = iter 71 20544929 := by
  decide +kernel
/-- Cell 4 at j = 247: u = 19 + 247*32 = 7923, B = 4563730, arrivals 81/173. -/
theorem cell4_arrivals :
    iter 81 4563730 = 1 ∧ iter 173 41073569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4563730 ↔ P 41073569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 172, value 2. -/
theorem cell4_meet : iter 172 4563730 = iter 172 41073569 := by
  decide +kernel
/-- Cell 5 at j = 247: u = 3 + 247*64 = 15811, B = 9107218, arrivals 166/90. -/
theorem cell5_arrivals :
    iter 166 9107218 = 1 ∧ iter 90 81964961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9107218 ↔ P 81964961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 9107218 = iter 165 81964961 := by
  decide +kernel
/-- Cell 6 at j = 247: u = 99 + 247*128 = 31715, B = 18267922, arrivals 148/75. -/
theorem cell6_arrivals :
    iter 148 18267922 = 1 ∧ iter 75 164411297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18267922 ↔ P 164411297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 18267922 ≠ iter k 164411297 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 247: u = 35 + 247*256 = 63267, B = 36441874, arrivals 141/60. -/
theorem cell7_arrivals :
    iter 141 36441874 = 1 ∧ iter 60 327976865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36441874 ↔ P 327976865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 36441874 ≠ iter k 327976865 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 247: u = 419 + 247*512 = 126883, B = 73084690, arrivals 61/85. -/
theorem cell8_arrivals :
    iter 61 73084690 = 1 ∧ iter 85 657762209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73084690 ↔ P 657762209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 84, value 2. -/
theorem cell8_meet : iter 84 73084690 = iter 84 657762209 := by
  decide +kernel
/-- Cell 9 at j = 247: u = 675 + 247*1024 = 253603, B = 146075410, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 146075410 = 1 ∧ iter 151 1314678689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146075410 ↔ P 1314678689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 2313569. -/
theorem cell9_meet : iter 25 146075410 = iter 25 1314678689 := by
  decide +kernel
/-- Cell 10 at j = 247: u = 163 + 247*2048 = 506019, B = 291467026, arrivals 87/79. -/
theorem cell10_arrivals :
    iter 87 291467026 = 1 ∧ iter 79 2623203233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291467026 ↔ P 2623203233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 86, value 2. -/
theorem cell10_meet : iter 86 291467026 = iter 86 2623203233 := by
  decide +kernel
/-- Cell 11 at j = 247: u = 1187 + 247*4096 = 1012899, B = 583429906, arrivals 172/96. -/
theorem cell11_arrivals :
    iter 172 583429906 = 1 ∧ iter 96 5250869153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583429906 ↔ P 5250869153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 583429906 = iter 171 5250869153 := by
  decide +kernel
/-- Cell 12 at j = 247: u = 7331 + 247*8192 = 2030755, B = 1169714962, arrivals 135/135. -/
theorem cell12_arrivals :
    iter 135 1169714962 = 1 ∧ iter 135 10527434657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169714962 ↔ P 10527434657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 88, value 33500. -/
theorem cell12_meet : iter 88 1169714962 = iter 88 10527434657 := by
  decide +kernel
/-- Cell 13 at j = 247: u = 3235 + 247*16384 = 4050083, B = 2332847890, arrivals 136/166. -/
theorem cell13_arrivals :
    iter 136 2332847890 = 1 ∧ iter 166 20995631009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2332847890 ↔ P 20995631009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 2332847890 = iter 165 20995631009 := by
  decide +kernel
/-- Cell 14 at j = 247: u = 11427 + 247*32768 = 8105123, B = 4668550930, arrivals 167/183. -/
theorem cell14_arrivals :
    iter 167 4668550930 = 1 ∧ iter 183 42016958369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4668550930 ↔ P 42016958369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 182, value 2. -/
theorem cell14_meet : iter 182 4668550930 = iter 182 42016958369 := by
  decide +kernel
/-- Cell 16 at j = 247: u = 27811 + 247*131072 = 32402595, B = 18663894802, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 18663894802 = 1 ∧ iter 158 167975053217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18663894802 ↔ P 167975053217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 520202. -/
theorem cell16_meet : iter 50 18663894802 = iter 50 167975053217 := by
  decide +kernel
/-- Cell 17 at j = 247: u = 224419 + 247*262144 = 64973987, B = 37425016594, arrivals 167/159. -/
theorem cell17_arrivals :
    iter 167 37425016594 = 1 ∧ iter 159 336825149345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37425016594 ↔ P 336825149345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 166, value 2. -/
theorem cell17_meet : iter 166 37425016594 = iter 166 336825149345 := by
  decide +kernel
/-- Cell 18 at j = 247: u = 93347 + 247*524288 = 129592483, B = 74645270290, arrivals 141/141. -/
theorem cell18_arrivals :
    iter 141 74645270290 = 1 ∧ iter 141 671807432609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74645270290 ↔ P 671807432609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 98, value 169094. -/
theorem cell18_meet : iter 98 74645270290 = iter 98 671807432609 := by
  decide +kernel
/-- Cell 28 at j = 247: u = 409824419 + 247*452984832 = 112297077923, B = 64683116883730, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 64683116883730 = 1 ∧ iter 211 582148051953569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64683116883730 ↔ P 582148051953569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 102, value 1017542. -/
theorem cell28_meet : iter 102 64683116883730 = iter 102 582148051953569 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 247: [1, 6, 7]. -/
theorem never_meet_cells (k : Nat) :
    iter k 569746 ≠ iter k 5127713 ∧
    iter k 18267922 ≠ iter k 164411297 ∧
    iter k 36441874 ≠ iter k 327976865 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell7_never_meet k⟩

end GuardedOutstandingJ247

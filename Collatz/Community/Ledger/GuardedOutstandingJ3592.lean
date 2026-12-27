set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3592.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3592, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3592 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3592.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3592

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










/-- Cell 0 at j = 3592: u = 0 + 3592*2 = 7184, B = 4138066, arrivals 65/168. -/
theorem cell0_arrivals :
    iter 65 4138066 = 1 ∧ iter 168 37242593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4138066 ↔ P 37242593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4138066 ≠ iter k 37242593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3592: u = 1 + 3592*4 = 14369, B = 8276626, arrivals 188/104. -/
theorem cell1_arrivals :
    iter 188 8276626 = 1 ∧ iter 104 74489633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8276626 ↔ P 74489633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 187, value 2. -/
theorem cell1_meet : iter 187 8276626 = iter 187 74489633 := by
  decide +kernel
/-- Cell 2 at j = 3592: u = 7 + 3592*8 = 28743, B = 16556050, arrivals 216/113. -/
theorem cell2_arrivals :
    iter 216 16556050 = 1 ∧ iter 113 149004449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16556050 ↔ P 149004449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16556050 ≠ iter k 149004449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3592: u = 11 + 3592*16 = 57483, B = 33110290, arrivals 133/171. -/
theorem cell3_arrivals :
    iter 133 33110290 = 1 ∧ iter 171 297992609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33110290 ↔ P 297992609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 33110290 = iter 170 297992609 := by
  decide +kernel
/-- Cell 4 at j = 3592: u = 19 + 3592*32 = 114963, B = 66218770, arrivals 199/115. -/
theorem cell4_arrivals :
    iter 199 66218770 = 1 ∧ iter 115 595968929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66218770 ↔ P 595968929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 198, value 2. -/
theorem cell4_meet : iter 198 66218770 = iter 198 595968929 := by
  decide +kernel
/-- Cell 5 at j = 3592: u = 3 + 3592*64 = 229891, B = 132417298, arrivals 192/135. -/
theorem cell5_arrivals :
    iter 192 132417298 = 1 ∧ iter 135 1191755681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132417298 ↔ P 1191755681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 132417298 ≠ iter k 1191755681 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3592: u = 99 + 3592*128 = 459875, B = 264888082, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 264888082 = 1 ∧ iter 155 2383992737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264888082 ↔ P 2383992737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 25172066. -/
theorem cell6_meet : iter 24 264888082 = iter 24 2383992737 := by
  decide +kernel
/-- Cell 7 at j = 3592: u = 35 + 3592*256 = 919587, B = 529682194, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 529682194 = 1 ∧ iter 118 4767139745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529682194 ↔ P 4767139745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53028029. -/
theorem cell7_meet : iter 16 529682194 = iter 16 4767139745 := by
  decide +kernel
/-- Cell 8 at j = 3592: u = 419 + 3592*512 = 1839523, B = 1059565330, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1059565330 = 1 ∧ iter 100 9536087969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059565330 ↔ P 9536087969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 79557131. -/
theorem cell8_meet : iter 18 1059565330 = iter 18 9536087969 := by
  decide +kernel
/-- Cell 9 at j = 3592: u = 675 + 3592*1024 = 3678883, B = 2119036690, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 2119036690 = 1 ∧ iter 101 19071330209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2119036690 ↔ P 19071330209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 44748902. -/
theorem cell9_meet : iter 23 2119036690 = iter 23 19071330209 := by
  decide +kernel
/-- Cell 10 at j = 3592: u = 163 + 3592*2048 = 7356579, B = 4237389586, arrivals 121/151. -/
theorem cell10_arrivals :
    iter 121 4237389586 = 1 ∧ iter 151 38136506273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4237389586 ↔ P 38136506273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 4237389586 = iter 150 38136506273 := by
  decide +kernel
/-- Cell 11 at j = 3592: u = 1187 + 3592*4096 = 14714019, B = 8475275026, arrivals 206/206. -/
theorem cell11_arrivals :
    iter 206 8475275026 = 1 ∧ iter 206 76277475233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8475275026 ↔ P 76277475233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 82, value 191774. -/
theorem cell11_meet : iter 82 8475275026 = iter 82 76277475233 := by
  decide +kernel
/-- Cell 12 at j = 3592: u = 7331 + 3592*8192 = 29432995, B = 16953405202, arrivals 123/153. -/
theorem cell12_arrivals :
    iter 123 16953405202 = 1 ∧ iter 153 152580646817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16953405202 ↔ P 152580646817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 16953405202 = iter 152 152580646817 := by
  decide +kernel
/-- Cell 13 at j = 3592: u = 3235 + 3592*16384 = 58854563, B = 33900228370, arrivals 189/311. -/
theorem cell13_arrivals :
    iter 189 33900228370 = 1 ∧ iter 311 305102055329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33900228370 ↔ P 305102055329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 310, value 2. -/
theorem cell13_meet : iter 310 33900228370 = iter 310 305102055329 := by
  decide +kernel
/-- Cell 14 at j = 3592: u = 11427 + 3592*32768 = 117714083, B = 67803311890, arrivals 182/125. -/
theorem cell14_arrivals :
    iter 182 67803311890 = 1 ∧ iter 125 610229807009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67803311890 ↔ P 610229807009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67803311890 ≠ iter k 610229807009 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3592: u = 27811 + 3592*131072 = 470838435, B = 271202938642, arrivals 108/203. -/
theorem cell16_arrivals :
    iter 108 271202938642 = 1 ∧ iter 203 2440826447777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271202938642 ↔ P 2440826447777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 271202938642 ≠ iter k 2440826447777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3592: u = 224419 + 3592*262144 = 941845667, B = 542503104274, arrivals 147/223. -/
theorem cell17_arrivals :
    iter 147 542503104274 = 1 ∧ iter 223 4882527938465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542503104274 ↔ P 4882527938465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 542503104274 = iter 222 4882527938465 := by
  decide +kernel
/-- Cell 18 at j = 3592: u = 93347 + 3592*524288 = 1883335843, B = 1084801445650, arrivals 148/205. -/
theorem cell18_arrivals :
    iter 148 1084801445650 = 1 ∧ iter 205 9763213010849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084801445650 ↔ P 9763213010849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1084801445650 ≠ iter k 9763213010849 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3592: u = 409824419 + 3592*452984832 = 1627531340963, B = 937458052394770, arrivals 294/199. -/
theorem cell28_arrivals :
    iter 294 937458052394770 = 1 ∧ iter 199 8437122471552929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937458052394770 ↔ P 8437122471552929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 937458052394770 ≠ iter k 8437122471552929 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3592: [0, 2, 5, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4138066 ≠ iter k 37242593 ∧
    iter k 16556050 ≠ iter k 149004449 ∧
    iter k 132417298 ≠ iter k 1191755681 ∧
    iter k 67803311890 ≠ iter k 610229807009 ∧
    iter k 271202938642 ≠ iter k 2440826447777 ∧
    iter k 1084801445650 ≠ iter k 9763213010849 ∧
    iter k 937458052394770 ≠ iter k 8437122471552929 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3592

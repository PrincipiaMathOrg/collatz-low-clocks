set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1964.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1964, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1964 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1964.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1964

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










/-- Cell 0 at j = 1964: u = 0 + 1964*2 = 3928, B = 2262610, arrivals 61/175. -/
theorem cell0_arrivals :
    iter 61 2262610 = 1 ∧ iter 175 20363489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2262610 ↔ P 20363489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 174, value 2. -/
theorem cell0_meet : iter 174 2262610 = iter 174 20363489 := by
  decide +kernel
/-- Cell 1 at j = 1964: u = 1 + 1964*4 = 7857, B = 4525714, arrivals 184/100. -/
theorem cell1_arrivals :
    iter 184 4525714 = 1 ∧ iter 100 40731425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4525714 ↔ P 40731425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 183, value 2. -/
theorem cell1_meet : iter 183 4525714 = iter 183 40731425 := by
  decide +kernel
/-- Cell 2 at j = 1964: u = 7 + 1964*8 = 15719, B = 9054226, arrivals 109/166. -/
theorem cell2_arrivals :
    iter 109 9054226 = 1 ∧ iter 166 81488033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9054226 ↔ P 81488033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9054226 ≠ iter k 81488033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1964: u = 11 + 1964*16 = 31435, B = 18106642, arrivals 110/113. -/
theorem cell3_arrivals :
    iter 110 18106642 = 1 ∧ iter 113 162959777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18106642 ↔ P 162959777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18106642 ≠ iter k 162959777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1964: u = 19 + 1964*32 = 62867, B = 36211474, arrivals 65/168. -/
theorem cell4_arrivals :
    iter 65 36211474 = 1 ∧ iter 168 325903265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36211474 ↔ P 325903265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36211474 ≠ iter k 325903265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1964: u = 3 + 1964*64 = 125699, B = 72402706, arrivals 80/123. -/
theorem cell5_arrivals :
    iter 80 72402706 = 1 ∧ iter 123 651624353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72402706 ↔ P 651624353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72402706 ≠ iter k 651624353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1964: u = 99 + 1964*128 = 251491, B = 144858898, arrivals 116/97. -/
theorem cell6_arrivals :
    iter 116 144858898 = 1 ∧ iter 97 1303730081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144858898 ↔ P 1303730081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 144858898 ≠ iter k 1303730081 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1964: u = 35 + 1964*256 = 502819, B = 289623826, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 289623826 = 1 ∧ iter 171 2606614433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289623826 ↔ P 2606614433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28995086. -/
theorem cell7_meet : iter 16 289623826 = iter 16 2606614433 := by
  decide +kernel
/-- Cell 8 at j = 1964: u = 419 + 1964*512 = 1005987, B = 579448594, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 579448594 = 1 ∧ iter 153 5215037345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579448594 ↔ P 5215037345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 95, value 3503. -/
theorem cell8_meet : iter 95 579448594 = iter 95 5215037345 := by
  decide +kernel
/-- Cell 9 at j = 1964: u = 675 + 1964*1024 = 2011811, B = 1158803218, arrivals 181/119. -/
theorem cell9_arrivals :
    iter 181 1158803218 = 1 ∧ iter 119 10429228961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158803218 ↔ P 10429228961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 180, value 2. -/
theorem cell9_meet : iter 180 1158803218 = iter 180 10429228961 := by
  decide +kernel
/-- Cell 10 at j = 1964: u = 163 + 1964*2048 = 4022435, B = 2316922642, arrivals 101/174. -/
theorem cell10_arrivals :
    iter 101 2316922642 = 1 ∧ iter 174 20852303777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2316922642 ↔ P 20852303777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2316922642 ≠ iter k 20852303777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1964: u = 1187 + 1964*4096 = 8045731, B = 4634341138, arrivals 121/156. -/
theorem cell11_arrivals :
    iter 121 4634341138 = 1 ∧ iter 156 41709070241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4634341138 ↔ P 41709070241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4634341138 ≠ iter k 41709070241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1964: u = 7331 + 1964*8192 = 16096419, B = 9271537426, arrivals 157/344. -/
theorem cell12_arrivals :
    iter 157 9271537426 = 1 ∧ iter 344 83443836833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9271537426 ↔ P 83443836833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9271537426 ≠ iter k 83443836833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1964: u = 3235 + 1964*16384 = 32181411, B = 18536492818, arrivals 158/223. -/
theorem cell13_arrivals :
    iter 158 18536492818 = 1 ∧ iter 223 166828435361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18536492818 ↔ P 166828435361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18536492818 ≠ iter k 166828435361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1964: u = 11427 + 1964*32768 = 64367779, B = 37075840786, arrivals 113/124. -/
theorem cell14_arrivals :
    iter 113 37075840786 = 1 ∧ iter 124 333682567073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37075840786 ↔ P 333682567073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37075840786 ≠ iter k 333682567073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1964: u = 27811 + 1964*131072 = 257453219, B = 148293054226, arrivals 164/123. -/
theorem cell16_arrivals :
    iter 164 148293054226 = 1 ∧ iter 123 1334637488033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148293054226 ↔ P 1334637488033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 148293054226 ≠ iter k 1334637488033 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1964: u = 224419 + 1964*262144 = 515075235, B = 296683335442, arrivals 108/227. -/
theorem cell17_arrivals :
    iter 108 296683335442 = 1 ∧ iter 227 2670150018977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296683335442 ↔ P 2670150018977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 296683335442 ≠ iter k 2670150018977 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1964: u = 93347 + 1964*524288 = 1029794979, B = 593161907986, arrivals 228/228. -/
theorem cell18_arrivals :
    iter 228 593161907986 = 1 ∧ iter 228 5338457171873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593161907986 ↔ P 5338457171873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 67032623. -/
theorem cell18_meet : iter 67 593161907986 = iter 67 5338457171873 := by
  decide +kernel
/-- Cell 28 at j = 1964: u = 409824419 + 1964*452984832 = 890072034467, B = 512681491853074, arrivals 225/187. -/
theorem cell28_arrivals :
    iter 225 512681491853074 = 1 ∧ iter 187 4614133426677665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512681491853074 ↔ P 4614133426677665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 224, value 2. -/
theorem cell28_meet : iter 224 512681491853074 = iter 224 4614133426677665 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 1964: [2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9054226 ≠ iter k 81488033 ∧
    iter k 18106642 ≠ iter k 162959777 ∧
    iter k 36211474 ≠ iter k 325903265 ∧
    iter k 72402706 ≠ iter k 651624353 ∧
    iter k 144858898 ≠ iter k 1303730081 ∧
    iter k 2316922642 ≠ iter k 20852303777 ∧
    iter k 4634341138 ≠ iter k 41709070241 ∧
    iter k 9271537426 ≠ iter k 83443836833 ∧
    iter k 18536492818 ≠ iter k 166828435361 ∧
    iter k 37075840786 ≠ iter k 333682567073 ∧
    iter k 148293054226 ≠ iter k 1334637488033 ∧
    iter k 296683335442 ≠ iter k 2670150018977 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1964

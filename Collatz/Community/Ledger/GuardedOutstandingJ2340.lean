set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2340.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2340, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2340 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2340.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2340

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










/-- Cell 0 at j = 2340: u = 0 + 2340*2 = 4680, B = 2695762, arrivals 77/145. -/
theorem cell0_arrivals :
    iter 77 2695762 = 1 ∧ iter 145 24261857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2695762 ↔ P 24261857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 2695762 = iter 144 24261857 := by
  decide +kernel
/-- Cell 1 at j = 2340: u = 1 + 2340*4 = 9361, B = 5392018, arrivals 62/189. -/
theorem cell1_arrivals :
    iter 62 5392018 = 1 ∧ iter 189 48528161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5392018 ↔ P 48528161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5392018 ≠ iter k 48528161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2340: u = 7 + 2340*8 = 18727, B = 10786834, arrivals 236/144. -/
theorem cell2_arrivals :
    iter 236 10786834 = 1 ∧ iter 144 97081505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10786834 ↔ P 97081505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 235, value 2. -/
theorem cell2_meet : iter 235 10786834 = iter 235 97081505 := by
  decide +kernel
/-- Cell 3 at j = 2340: u = 11 + 2340*16 = 37451, B = 21571858, arrivals 164/164. -/
theorem cell3_arrivals :
    iter 164 21571858 = 1 ∧ iter 164 194146721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21571858 ↔ P 194146721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 79076. -/
theorem cell3_meet : iter 81 21571858 = iter 81 194146721 := by
  decide +kernel
/-- Cell 4 at j = 2340: u = 19 + 2340*32 = 74899, B = 43141906, arrivals 154/154. -/
theorem cell4_arrivals :
    iter 154 43141906 = 1 ∧ iter 154 388277153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43141906 ↔ P 388277153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 3644210. -/
theorem cell4_meet : iter 21 43141906 = iter 21 388277153 := by
  decide +kernel
/-- Cell 5 at j = 2340: u = 3 + 2340*64 = 149763, B = 86263570, arrivals 212/82. -/
theorem cell5_arrivals :
    iter 212 86263570 = 1 ∧ iter 82 776372129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86263570 ↔ P 776372129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 211, value 2. -/
theorem cell5_meet : iter 211 86263570 = iter 211 776372129 := by
  decide +kernel
/-- Cell 6 at j = 2340: u = 99 + 2340*128 = 299619, B = 172580626, arrivals 67/67. -/
theorem cell6_arrivals :
    iter 67 172580626 = 1 ∧ iter 67 1553225633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172580626 ↔ P 1553225633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 1297280. -/
theorem cell6_meet : iter 34 172580626 = iter 34 1553225633 := by
  decide +kernel
/-- Cell 7 at j = 2340: u = 35 + 2340*256 = 599075, B = 345067282, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 345067282 = 1 ∧ iter 157 3105605537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345067282 ↔ P 3105605537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34545692. -/
theorem cell7_meet : iter 16 345067282 = iter 16 3105605537 := by
  decide +kernel
/-- Cell 8 at j = 2340: u = 419 + 2340*512 = 1198499, B = 690335506, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 690335506 = 1 ∧ iter 150 6213019553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690335506 ↔ P 6213019553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 95, value 155. -/
theorem cell8_meet : iter 95 690335506 = iter 95 6213019553 := by
  decide +kernel
/-- Cell 9 at j = 2340: u = 675 + 2340*1024 = 2396835, B = 1380577042, arrivals 243/154. -/
theorem cell9_arrivals :
    iter 243 1380577042 = 1 ∧ iter 154 12425193377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1380577042 ↔ P 12425193377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1380577042 ≠ iter k 12425193377 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2340: u = 163 + 2340*2048 = 4792483, B = 2760470290, arrivals 87/141. -/
theorem cell10_arrivals :
    iter 87 2760470290 = 1 ∧ iter 141 24844232609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2760470290 ↔ P 24844232609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 140, value 2. -/
theorem cell10_meet : iter 140 2760470290 = iter 140 24844232609 := by
  decide +kernel
/-- Cell 11 at j = 2340: u = 1187 + 2340*4096 = 9585827, B = 5521436434, arrivals 153/153. -/
theorem cell11_arrivals :
    iter 153 5521436434 = 1 ∧ iter 153 49692927905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5521436434 ↔ P 49692927905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 87449483. -/
theorem cell11_meet : iter 25 5521436434 = iter 25 49692927905 := by
  decide +kernel
/-- Cell 12 at j = 2340: u = 7331 + 2340*8192 = 19176611, B = 11045728018, arrivals 154/227. -/
theorem cell12_arrivals :
    iter 154 11045728018 = 1 ∧ iter 227 99411552161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11045728018 ↔ P 99411552161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11045728018 ≠ iter k 99411552161 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2340: u = 3235 + 2340*16384 = 38341795, B = 22084874002, arrivals 182/182. -/
theorem cell13_arrivals :
    iter 182 22084874002 = 1 ∧ iter 182 198763866017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22084874002 ↔ P 198763866017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 90, value 52706. -/
theorem cell13_meet : iter 90 22084874002 = iter 90 198763866017 := by
  decide +kernel
/-- Cell 14 at j = 2340: u = 11427 + 2340*32768 = 76688547, B = 44172603154, arrivals 110/248. -/
theorem cell14_arrivals :
    iter 110 44172603154 = 1 ∧ iter 248 397553428385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44172603154 ↔ P 397553428385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 247, value 2. -/
theorem cell14_meet : iter 247 44172603154 = iter 247 397553428385 := by
  decide +kernel
/-- Cell 16 at j = 2340: u = 27811 + 2340*131072 = 306736291, B = 176680103698, arrivals 112/193. -/
theorem cell16_arrivals :
    iter 112 176680103698 = 1 ∧ iter 193 1590120933281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176680103698 ↔ P 1590120933281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 176680103698 ≠ iter k 1590120933281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2340: u = 224419 + 2340*262144 = 613641379, B = 353457434386, arrivals 110/194. -/
theorem cell17_arrivals :
    iter 110 353457434386 = 1 ∧ iter 194 3181116909473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353457434386 ↔ P 3181116909473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 353457434386 = iter 193 3181116909473 := by
  decide +kernel
/-- Cell 18 at j = 2340: u = 93347 + 2340*524288 = 1226927267, B = 706710105874, arrivals 179/168. -/
theorem cell18_arrivals :
    iter 179 706710105874 = 1 ∧ iter 168 6360390952865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706710105874 ↔ P 6360390952865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 706710105874 ≠ iter k 6360390952865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2340: u = 409824419 + 2340*452984832 = 1060394331299, B = 610787134828306, arrivals 238/257. -/
theorem cell28_arrivals :
    iter 238 610787134828306 = 1 ∧ iter 257 5497084213454753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610787134828306 ↔ P 5497084213454753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 610787134828306 ≠ iter k 5497084213454753 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2340: [1, 9, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5392018 ≠ iter k 48528161 ∧
    iter k 1380577042 ≠ iter k 12425193377 ∧
    iter k 11045728018 ≠ iter k 99411552161 ∧
    iter k 176680103698 ≠ iter k 1590120933281 ∧
    iter k 706710105874 ≠ iter k 6360390952865 ∧
    iter k 610787134828306 ≠ iter k 5497084213454753 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2340

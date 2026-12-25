set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2583.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2583, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2583 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2583.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2583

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










/-- Cell 0 at j = 2583: u = 0 + 2583*2 = 5166, B = 2975698, arrivals 66/204. -/
theorem cell0_arrivals :
    iter 66 2975698 = 1 ∧ iter 204 26781281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2975698 ↔ P 26781281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 203, value 2. -/
theorem cell0_meet : iter 203 2975698 = iter 203 26781281 := by
  decide +kernel
/-- Cell 1 at j = 2583: u = 1 + 2583*4 = 10333, B = 5951890, arrivals 102/132. -/
theorem cell1_arrivals :
    iter 102 5951890 = 1 ∧ iter 132 53567009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5951890 ↔ P 53567009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5951890 = iter 131 53567009 := by
  decide +kernel
/-- Cell 2 at j = 2583: u = 7 + 2583*8 = 20671, B = 11906578, arrivals 114/111. -/
theorem cell2_arrivals :
    iter 114 11906578 = 1 ∧ iter 111 107159201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11906578 ↔ P 107159201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11906578 ≠ iter k 107159201 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2583: u = 11 + 2583*16 = 41339, B = 23811346, arrivals 188/188. -/
theorem cell3_arrivals :
    iter 188 23811346 = 1 ∧ iter 188 214302113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23811346 ↔ P 214302113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 5690. -/
theorem cell3_meet : iter 142 23811346 = iter 142 214302113 := by
  decide +kernel
/-- Cell 4 at j = 2583: u = 19 + 2583*32 = 82675, B = 47620882, arrivals 100/189. -/
theorem cell4_arrivals :
    iter 100 47620882 = 1 ∧ iter 189 428587937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47620882 ↔ P 428587937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47620882 ≠ iter k 428587937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2583: u = 3 + 2583*64 = 165315, B = 95221522, arrivals 171/198. -/
theorem cell5_arrivals :
    iter 171 95221522 = 1 ∧ iter 198 856993697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95221522 ↔ P 856993697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 95221522 ≠ iter k 856993697 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2583: u = 99 + 2583*128 = 330723, B = 190496530, arrivals 72/72. -/
theorem cell6_arrivals :
    iter 72 190496530 = 1 ∧ iter 72 1714468769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190496530 ↔ P 1714468769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 10182773. -/
theorem cell6_meet : iter 28 190496530 = iter 28 1714468769 := by
  decide +kernel
/-- Cell 7 at j = 2583: u = 35 + 2583*256 = 661283, B = 380899090, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 380899090 = 1 ∧ iter 135 3428091809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380899090 ↔ P 3428091809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 66, value 774812. -/
theorem cell7_meet : iter 66 380899090 = iter 66 3428091809 := by
  decide +kernel
/-- Cell 8 at j = 2583: u = 419 + 2583*512 = 1322915, B = 761999122, arrivals 136/174. -/
theorem cell8_arrivals :
    iter 136 761999122 = 1 ∧ iter 174 6857992097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761999122 ↔ P 6857992097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 761999122 = iter 173 6857992097 := by
  decide +kernel
/-- Cell 9 at j = 2583: u = 675 + 2583*1024 = 2645667, B = 1523904274, arrivals 105/105. -/
theorem cell9_arrivals :
    iter 105 1523904274 = 1 ∧ iter 105 13715138465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1523904274 ↔ P 13715138465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 2545580. -/
theorem cell9_meet : iter 33 1523904274 = iter 33 13715138465 := by
  decide +kernel
/-- Cell 10 at j = 2583: u = 163 + 2583*2048 = 5290147, B = 3047124754, arrivals 76/122. -/
theorem cell10_arrivals :
    iter 76 3047124754 = 1 ∧ iter 122 27424122785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3047124754 ↔ P 27424122785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 121, value 2. -/
theorem cell10_meet : iter 121 3047124754 = iter 121 27424122785 := by
  decide +kernel
/-- Cell 11 at j = 2583: u = 1187 + 2583*4096 = 10581155, B = 6094745362, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 6094745362 = 1 ∧ iter 177 54852708257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6094745362 ↔ P 54852708257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 70, value 774857. -/
theorem cell11_meet : iter 70 6094745362 = iter 70 54852708257 := by
  decide +kernel
/-- Cell 12 at j = 2583: u = 7331 + 2583*8192 = 21167267, B = 12192345874, arrivals 124/216. -/
theorem cell12_arrivals :
    iter 124 12192345874 = 1 ∧ iter 216 109731112865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12192345874 ↔ P 109731112865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 12192345874 = iter 215 109731112865 := by
  decide +kernel
/-- Cell 13 at j = 2583: u = 3235 + 2583*16384 = 42323107, B = 24378109714, arrivals 125/141. -/
theorem cell13_arrivals :
    iter 125 24378109714 = 1 ∧ iter 141 219402987425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24378109714 ↔ P 219402987425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 140, value 2. -/
theorem cell13_meet : iter 140 24378109714 = iter 140 219402987425 := by
  decide +kernel
/-- Cell 14 at j = 2583: u = 11427 + 2583*32768 = 84651171, B = 48759074578, arrivals 123/256. -/
theorem cell14_arrivals :
    iter 123 48759074578 = 1 ∧ iter 256 438831671201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48759074578 ↔ P 438831671201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48759074578 ≠ iter k 438831671201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2583: u = 27811 + 2583*131072 = 338586787, B = 195025989394, arrivals 144/82. -/
theorem cell16_arrivals :
    iter 144 195025989394 = 1 ∧ iter 82 1755233904545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195025989394 ↔ P 1755233904545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 143, value 2. -/
theorem cell16_meet : iter 143 195025989394 = iter 143 1755233904545 := by
  decide +kernel
/-- Cell 17 at j = 2583: u = 224419 + 2583*262144 = 677342371, B = 390149205778, arrivals 129/145. -/
theorem cell17_arrivals :
    iter 129 390149205778 = 1 ∧ iter 145 3511342852001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390149205778 ↔ P 3511342852001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 390149205778 = iter 144 3511342852001 := by
  decide +kernel
/-- Cell 18 at j = 2583: u = 93347 + 2583*524288 = 1354329251, B = 780093648658, arrivals 184/146. -/
theorem cell18_arrivals :
    iter 184 780093648658 = 1 ∧ iter 146 7020842837921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780093648658 ↔ P 7020842837921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 780093648658 = iter 183 7020842837921 := by
  decide +kernel
/-- Cell 28 at j = 2583: u = 409824419 + 2583*452984832 = 1170469645475, B = 674190515793682, arrivals 246/246. -/
theorem cell28_arrivals :
    iter 246 674190515793682 = 1 ∧ iter 246 6067714642143137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674190515793682 ↔ P 6067714642143137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 105580296929. -/
theorem cell28_meet : iter 38 674190515793682 = iter 38 6067714642143137 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2583: [2, 4, 5, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11906578 ≠ iter k 107159201 ∧
    iter k 47620882 ≠ iter k 428587937 ∧
    iter k 95221522 ≠ iter k 856993697 ∧
    iter k 48759074578 ≠ iter k 438831671201 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2583

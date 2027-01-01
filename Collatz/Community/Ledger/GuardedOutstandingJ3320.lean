set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3320.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3320, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3320 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3320.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3320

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










/-- Cell 0 at j = 3320: u = 0 + 3320*2 = 6640, B = 3824722, arrivals 160/122. -/
theorem cell0_arrivals :
    iter 160 3824722 = 1 ∧ iter 122 34422497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3824722 ↔ P 34422497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3824722 = iter 159 34422497 := by
  decide +kernel
/-- Cell 1 at j = 3320: u = 1 + 3320*4 = 13281, B = 7649938, arrivals 134/134. -/
theorem cell1_arrivals :
    iter 134 7649938 = 1 ∧ iter 134 68849441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7649938 ↔ P 68849441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 122816. -/
theorem cell1_meet : iter 44 7649938 = iter 44 68849441 := by
  decide +kernel
/-- Cell 2 at j = 3320: u = 7 + 3320*8 = 26567, B = 15302674, arrivals 86/124. -/
theorem cell2_arrivals :
    iter 86 15302674 = 1 ∧ iter 124 137724065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15302674 ↔ P 137724065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15302674 = iter 123 137724065 := by
  decide +kernel
/-- Cell 3 at j = 3320: u = 11 + 3320*16 = 53131, B = 30603538, arrivals 171/182. -/
theorem cell3_arrivals :
    iter 171 30603538 = 1 ∧ iter 182 275431841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30603538 ↔ P 275431841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30603538 ≠ iter k 275431841 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3320: u = 19 + 3320*32 = 106259, B = 61205266, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 61205266 = 1 ∧ iter 137 550847393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61205266 ↔ P 550847393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 65, value 27668. -/
theorem cell4_meet : iter 65 61205266 = iter 65 550847393 := by
  decide +kernel
/-- Cell 5 at j = 3320: u = 3 + 3320*64 = 212483, B = 122390290, arrivals 211/165. -/
theorem cell5_arrivals :
    iter 211 122390290 = 1 ∧ iter 165 1101512609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122390290 ↔ P 1101512609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 210, value 2. -/
theorem cell5_meet : iter 210 122390290 = iter 210 1101512609 := by
  decide +kernel
/-- Cell 6 at j = 3320: u = 99 + 3320*128 = 425059, B = 244834066, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 244834066 = 1 ∧ iter 139 2203506593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244834066 ↔ P 2203506593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 129404. -/
theorem cell6_meet : iter 41 244834066 = iter 41 2203506593 := by
  decide +kernel
/-- Cell 7 at j = 3320: u = 35 + 3320*256 = 849955, B = 489574162, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 489574162 = 1 ∧ iter 167 4406167457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489574162 ↔ P 4406167457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49012697. -/
theorem cell7_meet : iter 16 489574162 = iter 16 4406167457 := by
  decide +kernel
/-- Cell 8 at j = 3320: u = 419 + 3320*512 = 1700259, B = 979349266, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 979349266 = 1 ∧ iter 103 8814143393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979349266 ↔ P 8814143393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 73534133. -/
theorem cell8_meet : iter 18 979349266 = iter 18 8814143393 := by
  decide +kernel
/-- Cell 9 at j = 3320: u = 675 + 3320*1024 = 3400355, B = 1958604562, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 1958604562 = 1 ∧ iter 96 17627441057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1958604562 ↔ P 17627441057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 11632772. -/
theorem cell9_meet : iter 28 1958604562 = iter 28 17627441057 := by
  decide +kernel
/-- Cell 10 at j = 3320: u = 163 + 3320*2048 = 6799523, B = 3916525330, arrivals 124/105. -/
theorem cell10_arrivals :
    iter 124 3916525330 = 1 ∧ iter 105 35248727969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3916525330 ↔ P 35248727969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3916525330 ≠ iter k 35248727969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3320: u = 1187 + 3320*4096 = 13599907, B = 7833546514, arrivals 144/209. -/
theorem cell11_arrivals :
    iter 144 7833546514 = 1 ∧ iter 209 70501918625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7833546514 ↔ P 70501918625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7833546514 ≠ iter k 70501918625 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3320: u = 7331 + 3320*8192 = 27204771, B = 15669948178, arrivals 118/218. -/
theorem cell12_arrivals :
    iter 118 15669948178 = 1 ∧ iter 218 141029533601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15669948178 ↔ P 141029533601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 15669948178 = iter 217 141029533601 := by
  decide +kernel
/-- Cell 13 at j = 3320: u = 3235 + 3320*16384 = 54398115, B = 31333314322, arrivals 146/154. -/
theorem cell13_arrivals :
    iter 146 31333314322 = 1 ∧ iter 154 281999828897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31333314322 ↔ P 281999828897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 31333314322 = iter 153 281999828897 := by
  decide +kernel
/-- Cell 14 at j = 3320: u = 11427 + 3320*32768 = 108801187, B = 62669483794, arrivals 174/109. -/
theorem cell14_arrivals :
    iter 174 62669483794 = 1 ∧ iter 109 564025354145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62669483794 ↔ P 564025354145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62669483794 ≠ iter k 564025354145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3320: u = 27811 + 3320*131072 = 435186851, B = 250667626258, arrivals 157/260. -/
theorem cell16_arrivals :
    iter 157 250667626258 = 1 ∧ iter 260 2256008636321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250667626258 ↔ P 2256008636321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 250667626258 ≠ iter k 2256008636321 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3320: u = 224419 + 3320*262144 = 870542499, B = 501432479506, arrivals 150/139. -/
theorem cell17_arrivals :
    iter 150 501432479506 = 1 ∧ iter 139 4512892315553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501432479506 ↔ P 4512892315553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 501432479506 ≠ iter k 4512892315553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3320: u = 93347 + 3320*524288 = 1740729507, B = 1002660196114, arrivals 178/178. -/
theorem cell18_arrivals :
    iter 178 1002660196114 = 1 ∧ iter 178 9023941765025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002660196114 ↔ P 9023941765025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 2306. -/
theorem cell18_meet : iter 81 1002660196114 = iter 81 9023941765025 := by
  decide +kernel
/-- Cell 28 at j = 3320: u = 409824419 + 3320*452984832 = 1504319466659, B = 866488012795666, arrivals 305/243. -/
theorem cell28_arrivals :
    iter 305 866488012795666 = 1 ∧ iter 243 7798392115160993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866488012795666 ↔ P 7798392115160993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 304, value 2. -/
theorem cell28_meet : iter 304 866488012795666 = iter 304 7798392115160993 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3320: [3, 10, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 30603538 ≠ iter k 275431841 ∧
    iter k 3916525330 ≠ iter k 35248727969 ∧
    iter k 7833546514 ≠ iter k 70501918625 ∧
    iter k 62669483794 ≠ iter k 564025354145 ∧
    iter k 250667626258 ≠ iter k 2256008636321 ∧
    iter k 501432479506 ≠ iter k 4512892315553 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3320

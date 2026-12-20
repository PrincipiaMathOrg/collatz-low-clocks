set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 135.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 135, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 135 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 135.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ135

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










/-- Cell 0 at j = 135: u = 0 + 135*2 = 270, B = 155602, arrivals 65/157. -/
theorem cell0_arrivals :
    iter 65 155602 = 1 ∧ iter 157 1400417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155602 ↔ P 1400417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 155602 = iter 156 1400417 := by
  decide +kernel
/-- Cell 1 at j = 135: u = 1 + 135*4 = 541, B = 311698, arrivals 39/88. -/
theorem cell1_arrivals :
    iter 39 311698 = 1 ∧ iter 88 2805281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311698 ↔ P 2805281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 311698 ≠ iter k 2805281 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 135: u = 7 + 135*8 = 1087, B = 626194, arrivals 132/121. -/
theorem cell2_arrivals :
    iter 132 626194 = 1 ∧ iter 121 5635745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626194 ↔ P 5635745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 626194 ≠ iter k 5635745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 135: u = 11 + 135*16 = 2171, B = 1250578, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 1250578 = 1 ∧ iter 114 11255201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1250578 ↔ P 11255201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 150410. -/
theorem cell3_meet : iter 30 1250578 = iter 30 11255201 := by
  decide +kernel
/-- Cell 4 at j = 135: u = 19 + 135*32 = 4339, B = 2499346, arrivals 77/207. -/
theorem cell4_arrivals :
    iter 77 2499346 = 1 ∧ iter 207 22494113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2499346 ↔ P 22494113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 206, value 2. -/
theorem cell4_meet : iter 206 2499346 = iter 206 22494113 := by
  decide +kernel
/-- Cell 5 at j = 135: u = 3 + 135*64 = 8643, B = 4978450, arrivals 176/176. -/
theorem cell5_arrivals :
    iter 176 4978450 = 1 ∧ iter 176 44806049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4978450 ↔ P 44806049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 94727. -/
theorem cell5_meet : iter 39 4978450 = iter 39 44806049 := by
  decide +kernel
/-- Cell 6 at j = 135: u = 99 + 135*128 = 17379, B = 10010386, arrivals 93/125. -/
theorem cell6_arrivals :
    iter 93 10010386 = 1 ∧ iter 125 90093473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10010386 ↔ P 90093473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 10010386 = iter 124 90093473 := by
  decide +kernel
/-- Cell 7 at j = 135: u = 35 + 135*256 = 34595, B = 19926802, arrivals 221/80. -/
theorem cell7_arrivals :
    iter 221 19926802 = 1 ∧ iter 80 179341217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19926802 ↔ P 179341217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 19926802 ≠ iter k 179341217 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 135: u = 419 + 135*512 = 69539, B = 40054546, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 40054546 = 1 ∧ iter 157 360490913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40054546 ↔ P 360490913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 428699. -/
theorem cell8_meet : iter 43 40054546 = iter 43 360490913 := by
  decide +kernel
/-- Cell 9 at j = 135: u = 675 + 135*1024 = 138915, B = 80015122, arrivals 82/85. -/
theorem cell9_arrivals :
    iter 82 80015122 = 1 ∧ iter 85 720136097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80015122 ↔ P 720136097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 80015122 ≠ iter k 720136097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 135: u = 163 + 135*2048 = 276643, B = 159346450, arrivals 64/121. -/
theorem cell10_arrivals :
    iter 64 159346450 = 1 ∧ iter 121 1434118049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159346450 ↔ P 1434118049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 159346450 ≠ iter k 1434118049 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 135: u = 1187 + 135*4096 = 554147, B = 319188754, arrivals 179/98. -/
theorem cell11_arrivals :
    iter 179 319188754 = 1 ∧ iter 98 2872698785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319188754 ↔ P 2872698785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 319188754 ≠ iter k 2872698785 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 135: u = 7331 + 135*8192 = 1113251, B = 641232658, arrivals 123/123. -/
theorem cell12_arrivals :
    iter 123 641232658 = 1 ∧ iter 123 5771093921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641232658 ↔ P 5771093921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 101, value 1640. -/
theorem cell12_meet : iter 101 641232658 = iter 101 5771093921 := by
  decide +kernel
/-- Cell 13 at j = 135: u = 3235 + 135*16384 = 2215075, B = 1275883282, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 1275883282 = 1 ∧ iter 162 11482949537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1275883282 ↔ P 11482949537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 607601. -/
theorem cell13_meet : iter 57 1275883282 = iter 57 11482949537 := by
  decide +kernel
/-- Cell 14 at j = 135: u = 11427 + 135*32768 = 4435107, B = 2554621714, arrivals 101/209. -/
theorem cell14_arrivals :
    iter 101 2554621714 = 1 ∧ iter 209 22991595425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2554621714 ↔ P 22991595425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 2554621714 = iter 208 22991595425 := by
  decide +kernel
/-- Cell 16 at j = 135: u = 27811 + 135*131072 = 17722531, B = 10208177938, arrivals 89/89. -/
theorem cell16_arrivals :
    iter 89 10208177938 = 1 ∧ iter 89 91873601441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10208177938 ↔ P 91873601441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 22736099. -/
theorem cell16_meet : iter 31 10208177938 = iter 31 91873601441 := by
  decide +kernel
/-- Cell 17 at j = 135: u = 224419 + 135*262144 = 35613859, B = 20513582866, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 20513582866 = 1 ∧ iter 174 184622245793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20513582866 ↔ P 184622245793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 90, value 16319. -/
theorem cell17_meet : iter 90 20513582866 = iter 90 184622245793 := by
  decide +kernel
/-- Cell 18 at j = 135: u = 93347 + 135*524288 = 70872227, B = 40822402834, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 40822402834 = 1 ∧ iter 137 367401625505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40822402834 ↔ P 367401625505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 114, value 344. -/
theorem cell18_meet : iter 114 40822402834 = iter 114 367401625505 := by
  decide +kernel
/-- Cell 28 at j = 135: u = 409824419 + 135*452984832 = 61562776739, B = 35460159401746, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 35460159401746 = 1 ∧ iter 180 319141434615713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35460159401746 ↔ P 319141434615713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 113, value 7355. -/
theorem cell28_meet : iter 113 35460159401746 = iter 113 319141434615713 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 135: [1, 2, 7, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 311698 ≠ iter k 2805281 ∧
    iter k 626194 ≠ iter k 5635745 ∧
    iter k 19926802 ≠ iter k 179341217 ∧
    iter k 80015122 ≠ iter k 720136097 ∧
    iter k 159346450 ≠ iter k 1434118049 ∧
    iter k 319188754 ≠ iter k 2872698785 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ135

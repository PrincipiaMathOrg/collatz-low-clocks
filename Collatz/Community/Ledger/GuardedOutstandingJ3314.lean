set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3314.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3314, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3314 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3314.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3314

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










/-- Cell 0 at j = 3314: u = 0 + 3314*2 = 6628, B = 3817810, arrivals 141/114. -/
theorem cell0_arrivals :
    iter 141 3817810 = 1 ∧ iter 114 34360289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3817810 ↔ P 34360289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3817810 ≠ iter k 34360289 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3314: u = 1 + 3314*4 = 13257, B = 7636114, arrivals 72/107. -/
theorem cell1_arrivals :
    iter 72 7636114 = 1 ∧ iter 107 68725025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7636114 ↔ P 68725025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7636114 ≠ iter k 68725025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3314: u = 7 + 3314*8 = 26519, B = 15275026, arrivals 105/143. -/
theorem cell2_arrivals :
    iter 105 15275026 = 1 ∧ iter 143 137475233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15275026 ↔ P 137475233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 15275026 = iter 142 137475233 := by
  decide +kernel
/-- Cell 3 at j = 3314: u = 11 + 3314*16 = 53035, B = 30548242, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 30548242 = 1 ∧ iter 163 274934177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30548242 ↔ P 274934177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 14696291. -/
theorem cell3_meet : iter 28 30548242 = iter 28 274934177 := by
  decide +kernel
/-- Cell 4 at j = 3314: u = 19 + 3314*32 = 106067, B = 61094674, arrivals 183/145. -/
theorem cell4_arrivals :
    iter 183 61094674 = 1 ∧ iter 145 549852065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61094674 ↔ P 549852065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 61094674 = iter 182 549852065 := by
  decide +kernel
/-- Cell 5 at j = 3314: u = 3 + 3314*64 = 212099, B = 122169106, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 122169106 = 1 ∧ iter 111 1099521953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122169106 ↔ P 1099521953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 56, value 349076. -/
theorem cell5_meet : iter 56 122169106 = iter 56 1099521953 := by
  decide +kernel
/-- Cell 6 at j = 3314: u = 99 + 3314*128 = 424291, B = 244391698, arrivals 147/101. -/
theorem cell6_arrivals :
    iter 147 244391698 = 1 ∧ iter 101 2199525281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244391698 ↔ P 2199525281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 244391698 = iter 146 2199525281 := by
  decide +kernel
/-- Cell 7 at j = 3314: u = 35 + 3314*256 = 848419, B = 488689426, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 488689426 = 1 ∧ iter 148 4398204833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488689426 ↔ P 4398204833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 3265292. -/
theorem cell7_meet : iter 31 488689426 = iter 31 4398204833 := by
  decide +kernel
/-- Cell 8 at j = 3314: u = 419 + 3314*512 = 1697187, B = 977579794, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 977579794 = 1 ∧ iter 103 8798218145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977579794 ↔ P 8798218145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 165152864. -/
theorem cell8_meet : iter 20 977579794 = iter 20 8798218145 := by
  decide +kernel
/-- Cell 9 at j = 3314: u = 675 + 3314*1024 = 3394211, B = 1955065618, arrivals 226/80. -/
theorem cell9_arrivals :
    iter 226 1955065618 = 1 ∧ iter 80 17595590561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1955065618 ↔ P 17595590561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 225, value 2. -/
theorem cell9_meet : iter 225 1955065618 = iter 225 17595590561 := by
  decide +kernel
/-- Cell 10 at j = 3314: u = 163 + 3314*2048 = 6787235, B = 3909447442, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 3909447442 = 1 ∧ iter 113 35185026977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3909447442 ↔ P 35185026977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 45, value 10460549. -/
theorem cell10_meet : iter 45 3909447442 = iter 45 35185026977 := by
  decide +kernel
/-- Cell 11 at j = 3314: u = 1187 + 3314*4096 = 13575331, B = 7819390738, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 7819390738 = 1 ∧ iter 171 70374516641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7819390738 ↔ P 70374516641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 47, value 141226355. -/
theorem cell11_meet : iter 47 7819390738 = iter 47 70374516641 := by
  decide +kernel
/-- Cell 12 at j = 3314: u = 7331 + 3314*8192 = 27155619, B = 15641636626, arrivals 153/153. -/
theorem cell12_arrivals :
    iter 153 15641636626 = 1 ∧ iter 153 140774729633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15641636626 ↔ P 140774729633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 60, value 931106. -/
theorem cell12_meet : iter 60 15641636626 = iter 60 140774729633 := by
  decide +kernel
/-- Cell 13 at j = 3314: u = 3235 + 3314*16384 = 54299811, B = 31276691218, arrivals 157/154. -/
theorem cell13_arrivals :
    iter 157 31276691218 = 1 ∧ iter 154 281490220961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31276691218 ↔ P 281490220961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31276691218 ≠ iter k 281490220961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3314: u = 11427 + 3314*32768 = 108604579, B = 62556237586, arrivals 174/120. -/
theorem cell14_arrivals :
    iter 174 62556237586 = 1 ∧ iter 120 563006138273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62556237586 ↔ P 563006138273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 62556237586 = iter 173 563006138273 := by
  decide +kernel
/-- Cell 16 at j = 3314: u = 27811 + 3314*131072 = 434400419, B = 250214641426, arrivals 160/176. -/
theorem cell16_arrivals :
    iter 160 250214641426 = 1 ∧ iter 176 2251931772833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250214641426 ↔ P 2251931772833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 250214641426 = iter 175 2251931772833 := by
  decide +kernel
/-- Cell 17 at j = 3314: u = 224419 + 3314*262144 = 868969635, B = 500526509842, arrivals 158/215. -/
theorem cell17_arrivals :
    iter 158 500526509842 = 1 ∧ iter 215 4504738588577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500526509842 ↔ P 4504738588577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 500526509842 ≠ iter k 4504738588577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3314: u = 93347 + 3314*524288 = 1737583779, B = 1000848256786, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 1000848256786 = 1 ∧ iter 189 9007634311073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000848256786 ↔ P 9007634311073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 502121207. -/
theorem cell18_meet : iter 49 1000848256786 = iter 49 9007634311073 := by
  decide +kernel
/-- Cell 28 at j = 3314: u = 409824419 + 3314*452984832 = 1501601557667, B = 864922497216274, arrivals 305/305. -/
theorem cell28_arrivals :
    iter 305 864922497216274 = 1 ∧ iter 305 7784302474946465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864922497216274 ↔ P 7784302474946465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 105, value 413289290. -/
theorem cell28_meet : iter 105 864922497216274 = iter 105 7784302474946465 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3314: [0, 1, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3817810 ≠ iter k 34360289 ∧
    iter k 7636114 ≠ iter k 68725025 ∧
    iter k 31276691218 ≠ iter k 281490220961 ∧
    iter k 500526509842 ≠ iter k 4504738588577 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3314

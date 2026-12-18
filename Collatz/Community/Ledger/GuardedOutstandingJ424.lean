set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 424.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 424, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 424 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 424.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ424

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










/-- Cell 0 at j = 424: u = 0 + 424*2 = 848, B = 488530, arrivals 138/222. -/
theorem cell0_arrivals :
    iter 138 488530 = 1 ∧ iter 222 4396769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488530 ↔ P 4396769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 221, value 2. -/
theorem cell0_meet : iter 221 488530 = iter 221 4396769 := by
  decide +kernel
/-- Cell 1 at j = 424: u = 1 + 424*4 = 1697, B = 977554, arrivals 101/158. -/
theorem cell1_arrivals :
    iter 101 977554 = 1 ∧ iter 158 8797985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977554 ↔ P 8797985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 977554 ≠ iter k 8797985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 424: u = 7 + 424*8 = 3399, B = 1957906, arrivals 121/102. -/
theorem cell2_arrivals :
    iter 121 1957906 = 1 ∧ iter 102 17621153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1957906 ↔ P 17621153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1957906 ≠ iter k 17621153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 424: u = 11 + 424*16 = 6795, B = 3914002, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 3914002 = 1 ∧ iter 160 35226017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3914002 ↔ P 35226017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 100, value 182. -/
theorem cell3_meet : iter 100 3914002 = iter 100 35226017 := by
  decide +kernel
/-- Cell 4 at j = 424: u = 19 + 424*32 = 13587, B = 7826194, arrivals 104/104. -/
theorem cell4_arrivals :
    iter 104 7826194 = 1 ∧ iter 104 70435745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7826194 ↔ P 70435745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 529463. -/
theorem cell4_meet : iter 34 7826194 = iter 34 70435745 := by
  decide +kernel
/-- Cell 5 at j = 424: u = 3 + 424*64 = 27139, B = 15632146, arrivals 124/86. -/
theorem cell5_arrivals :
    iter 124 15632146 = 1 ∧ iter 86 140689313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15632146 ↔ P 140689313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 15632146 = iter 123 140689313 := by
  decide +kernel
/-- Cell 6 at j = 424: u = 99 + 424*128 = 54371, B = 31317778, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 31317778 = 1 ∧ iter 106 281860001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31317778 ↔ P 281860001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 397262. -/
theorem cell6_meet : iter 38 31317778 = iter 38 281860001 := by
  decide +kernel
/-- Cell 7 at j = 424: u = 35 + 424*256 = 108579, B = 62541586, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 62541586 = 1 ∧ iter 88 562874273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62541586 ↔ P 562874273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6261221. -/
theorem cell7_meet : iter 16 62541586 = iter 16 562874273 := by
  decide +kernel
/-- Cell 8 at j = 424: u = 419 + 424*512 = 217507, B = 125284114, arrivals 230/230. -/
theorem cell8_arrivals :
    iter 230 125284114 = 1 ∧ iter 230 1127557025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125284114 ↔ P 1127557025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 9406919. -/
theorem cell8_meet : iter 18 125284114 = iter 18 1127557025 := by
  decide +kernel
/-- Cell 9 at j = 424: u = 675 + 424*1024 = 434851, B = 250474258, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 250474258 = 1 ∧ iter 166 2254268321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250474258 ↔ P 2254268321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 69, value 573194. -/
theorem cell9_meet : iter 69 250474258 = iter 69 2254268321 := by
  decide +kernel
/-- Cell 10 at j = 424: u = 163 + 424*2048 = 868515, B = 500264722, arrivals 148/91. -/
theorem cell10_arrivals :
    iter 148 500264722 = 1 ∧ iter 91 4502382497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500264722 ↔ P 4502382497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 500264722 ≠ iter k 4502382497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 424: u = 1187 + 424*4096 = 1737891, B = 1001025298, arrivals 214/138. -/
theorem cell11_arrivals :
    iter 214 1001025298 = 1 ∧ iter 138 9009227681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001025298 ↔ P 9009227681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 213, value 2. -/
theorem cell11_meet : iter 213 1001025298 = iter 213 9009227681 := by
  decide +kernel
/-- Cell 12 at j = 424: u = 7331 + 424*8192 = 3480739, B = 2004905746, arrivals 131/150. -/
theorem cell12_arrivals :
    iter 131 2004905746 = 1 ∧ iter 150 18044151713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2004905746 ↔ P 18044151713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2004905746 ≠ iter k 18044151713 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 424: u = 3235 + 424*16384 = 6950051, B = 4003229458, arrivals 159/143. -/
theorem cell13_arrivals :
    iter 159 4003229458 = 1 ∧ iter 143 36029065121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4003229458 ↔ P 36029065121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 4003229458 = iter 158 36029065121 := by
  decide +kernel
/-- Cell 14 at j = 424: u = 11427 + 424*32768 = 13905059, B = 8009314066, arrivals 217/198. -/
theorem cell14_arrivals :
    iter 217 8009314066 = 1 ∧ iter 198 72083826593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8009314066 ↔ P 72083826593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8009314066 ≠ iter k 72083826593 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 424: u = 27811 + 424*131072 = 55602339, B = 32026947346, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 32026947346 = 1 ∧ iter 146 288242526113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32026947346 ↔ P 288242526113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 81, value 17894. -/
theorem cell16_meet : iter 81 32026947346 = iter 81 288242526113 := by
  decide +kernel
/-- Cell 17 at j = 424: u = 224419 + 424*262144 = 111373475, B = 64151121682, arrivals 147/147. -/
theorem cell17_arrivals :
    iter 147 64151121682 = 1 ∧ iter 147 577360095137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64151121682 ↔ P 577360095137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 82, value 161291. -/
theorem cell17_meet : iter 82 64151121682 = iter 82 577360095137 := by
  decide +kernel
/-- Cell 18 at j = 424: u = 93347 + 424*524288 = 222391459, B = 128097480466, arrivals 164/118. -/
theorem cell18_arrivals :
    iter 164 128097480466 = 1 ∧ iter 118 1152877324193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128097480466 ↔ P 1152877324193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 128097480466 = iter 163 1152877324193 := by
  decide +kernel
/-- Cell 28 at j = 424: u = 409824419 + 424*452984832 = 192475393187, B = 110865826475794, arrivals 310/169. -/
theorem cell28_arrivals :
    iter 310 110865826475794 = 1 ∧ iter 169 997792438282145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110865826475794 ↔ P 997792438282145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 110865826475794 ≠ iter k 997792438282145 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 424: [1, 2, 10, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 977554 ≠ iter k 8797985 ∧
    iter k 1957906 ≠ iter k 17621153 ∧
    iter k 500264722 ≠ iter k 4502382497 ∧
    iter k 2004905746 ≠ iter k 18044151713 ∧
    iter k 8009314066 ≠ iter k 72083826593 ∧
    iter k 110865826475794 ≠ iter k 997792438282145 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ424

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3599.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3599, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3599 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3599.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3599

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










/-- Cell 0 at j = 3599: u = 0 + 3599*2 = 7198, B = 4146130, arrivals 57/92. -/
theorem cell0_arrivals :
    iter 57 4146130 = 1 ∧ iter 92 37315169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4146130 ↔ P 37315169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4146130 ≠ iter k 37315169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3599: u = 1 + 3599*4 = 14397, B = 8292754, arrivals 131/104. -/
theorem cell1_arrivals :
    iter 131 8292754 = 1 ∧ iter 104 74634785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8292754 ↔ P 74634785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8292754 ≠ iter k 74634785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3599: u = 7 + 3599*8 = 28799, B = 16588306, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 16588306 = 1 ∧ iter 86 149294753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16588306 ↔ P 149294753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 64, value 1667. -/
theorem cell2_meet : iter 64 16588306 = iter 64 149294753 := by
  decide +kernel
/-- Cell 3 at j = 3599: u = 11 + 3599*16 = 57595, B = 33174802, arrivals 198/95. -/
theorem cell3_arrivals :
    iter 198 33174802 = 1 ∧ iter 95 298573217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33174802 ↔ P 298573217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33174802 ≠ iter k 298573217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3599: u = 19 + 3599*32 = 115187, B = 66347794, arrivals 61/126. -/
theorem cell4_arrivals :
    iter 61 66347794 = 1 ∧ iter 126 597130145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66347794 ↔ P 597130145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66347794 ≠ iter k 597130145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3599: u = 3 + 3599*64 = 230339, B = 132675346, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 132675346 = 1 ∧ iter 89 1194078113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132675346 ↔ P 1194078113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 6304007. -/
theorem cell5_meet : iter 25 132675346 = iter 25 1194078113 := by
  decide +kernel
/-- Cell 6 at j = 3599: u = 99 + 3599*128 = 460771, B = 265404178, arrivals 90/147. -/
theorem cell6_arrivals :
    iter 90 265404178 = 1 ∧ iter 147 2388637601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265404178 ↔ P 2388637601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 265404178 ≠ iter k 2388637601 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3599: u = 35 + 3599*256 = 921379, B = 530714386, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 530714386 = 1 ∧ iter 113 4776429473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530714386 ↔ P 4776429473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 119545571. -/
theorem cell7_meet : iter 18 530714386 = iter 18 4776429473 := by
  decide +kernel
/-- Cell 8 at j = 3599: u = 419 + 3599*512 = 1843107, B = 1061629714, arrivals 92/114. -/
theorem cell8_arrivals :
    iter 92 1061629714 = 1 ∧ iter 114 9554667425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061629714 ↔ P 9554667425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 113, value 2. -/
theorem cell8_meet : iter 113 1061629714 = iter 113 9554667425 := by
  decide +kernel
/-- Cell 9 at j = 3599: u = 675 + 3599*1024 = 3686051, B = 2123165458, arrivals 150/139. -/
theorem cell9_arrivals :
    iter 150 2123165458 = 1 ∧ iter 139 19108489121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2123165458 ↔ P 19108489121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2123165458 ≠ iter k 19108489121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3599: u = 163 + 3599*2048 = 7370915, B = 4245647122, arrivals 102/224. -/
theorem cell10_arrivals :
    iter 102 4245647122 = 1 ∧ iter 224 38210824097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4245647122 ↔ P 38210824097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 223, value 2. -/
theorem cell10_meet : iter 223 4245647122 = iter 223 38210824097 := by
  decide +kernel
/-- Cell 11 at j = 3599: u = 1187 + 3599*4096 = 14742691, B = 8491790098, arrivals 95/225. -/
theorem cell11_arrivals :
    iter 95 8491790098 = 1 ∧ iter 225 76426110881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8491790098 ↔ P 76426110881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 8491790098 = iter 224 76426110881 := by
  decide +kernel
/-- Cell 12 at j = 3599: u = 7331 + 3599*8192 = 29490339, B = 16986435346, arrivals 188/207. -/
theorem cell12_arrivals :
    iter 188 16986435346 = 1 ∧ iter 207 152877918113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16986435346 ↔ P 152877918113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16986435346 ≠ iter k 152877918113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3599: u = 3235 + 3599*16384 = 58969251, B = 33966288658, arrivals 143/154. -/
theorem cell13_arrivals :
    iter 143 33966288658 = 1 ∧ iter 154 305696597921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33966288658 ↔ P 305696597921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33966288658 ≠ iter k 305696597921 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3599: u = 11427 + 3599*32768 = 117943459, B = 67935432466, arrivals 228/228. -/
theorem cell14_arrivals :
    iter 228 67935432466 = 1 ∧ iter 228 611418892193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67935432466 ↔ P 611418892193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 64704278. -/
theorem cell14_meet : iter 56 67935432466 = iter 56 611418892193 := by
  decide +kernel
/-- Cell 16 at j = 3599: u = 27811 + 3599*131072 = 471755939, B = 271731420946, arrivals 100/100. -/
theorem cell16_arrivals :
    iter 100 271731420946 = 1 ∧ iter 100 2445582788513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271731420946 ↔ P 2445582788513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 15957740. -/
theorem cell16_meet : iter 41 271731420946 = iter 41 2445582788513 := by
  decide +kernel
/-- Cell 17 at j = 3599: u = 224419 + 3599*262144 = 943680675, B = 543560068882, arrivals 123/123. -/
theorem cell17_arrivals :
    iter 123 543560068882 = 1 ∧ iter 123 4892040619937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543560068882 ↔ P 4892040619937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 44, value 323202035. -/
theorem cell17_meet : iter 44 543560068882 = iter 44 4892040619937 := by
  decide +kernel
/-- Cell 18 at j = 3599: u = 93347 + 3599*524288 = 1887005859, B = 1086915374866, arrivals 124/159. -/
theorem cell18_arrivals :
    iter 124 1086915374866 = 1 ∧ iter 159 9782238373793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086915374866 ↔ P 9782238373793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1086915374866 ≠ iter k 9782238373793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3599: u = 409824419 + 3599*452984832 = 1630702234787, B = 939284487237394, arrivals 229/218. -/
theorem cell28_arrivals :
    iter 229 939284487237394 = 1 ∧ iter 218 8453560385136545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939284487237394 ↔ P 8453560385136545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 939284487237394 ≠ iter k 8453560385136545 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3599: [0, 1, 3, 4, 6, 9, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4146130 ≠ iter k 37315169 ∧
    iter k 8292754 ≠ iter k 74634785 ∧
    iter k 33174802 ≠ iter k 298573217 ∧
    iter k 66347794 ≠ iter k 597130145 ∧
    iter k 265404178 ≠ iter k 2388637601 ∧
    iter k 2123165458 ≠ iter k 19108489121 ∧
    iter k 16986435346 ≠ iter k 152877918113 ∧
    iter k 33966288658 ≠ iter k 305696597921 ∧
    iter k 1086915374866 ≠ iter k 9782238373793 ∧
    iter k 939284487237394 ≠ iter k 8453560385136545 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3599

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3747.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3747, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3747 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3747.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3747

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










/-- Cell 0 at j = 3747: u = 0 + 3747*2 = 7494, B = 4316626, arrivals 73/133. -/
theorem cell0_arrivals :
    iter 73 4316626 = 1 ∧ iter 133 38849633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4316626 ↔ P 38849633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 4316626 = iter 132 38849633 := by
  decide +kernel
/-- Cell 1 at j = 3747: u = 1 + 3747*4 = 14989, B = 8633746, arrivals 134/131. -/
theorem cell1_arrivals :
    iter 134 8633746 = 1 ∧ iter 131 77703713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8633746 ↔ P 77703713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8633746 ≠ iter k 77703713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3747: u = 7 + 3747*8 = 29983, B = 17270290, arrivals 75/132. -/
theorem cell2_arrivals :
    iter 75 17270290 = 1 ∧ iter 132 155432609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17270290 ↔ P 155432609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17270290 ≠ iter k 155432609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3747: u = 11 + 3747*16 = 59963, B = 34538770, arrivals 160/136. -/
theorem cell3_arrivals :
    iter 160 34538770 = 1 ∧ iter 136 310848929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34538770 ↔ P 310848929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 34538770 = iter 159 310848929 := by
  decide +kernel
/-- Cell 4 at j = 3747: u = 19 + 3747*32 = 119923, B = 69075730, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 69075730 = 1 ∧ iter 142 621681569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69075730 ↔ P 621681569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 23105. -/
theorem cell4_meet : iter 48 69075730 = iter 48 621681569 := by
  decide +kernel
/-- Cell 5 at j = 3747: u = 3 + 3747*64 = 239811, B = 138131218, arrivals 138/181. -/
theorem cell5_arrivals :
    iter 138 138131218 = 1 ∧ iter 181 1243180961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138131218 ↔ P 1243180961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138131218 ≠ iter k 1243180961 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3747: u = 99 + 3747*128 = 479715, B = 276315922, arrivals 139/125. -/
theorem cell6_arrivals :
    iter 139 276315922 = 1 ∧ iter 125 2486843297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276315922 ↔ P 2486843297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 276315922 = iter 138 2486843297 := by
  decide +kernel
/-- Cell 7 at j = 3747: u = 35 + 3747*256 = 959267, B = 552537874, arrivals 210/140. -/
theorem cell7_arrivals :
    iter 210 552537874 = 1 ∧ iter 140 4972840865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552537874 ↔ P 4972840865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 209, value 2. -/
theorem cell7_meet : iter 209 552537874 = iter 209 4972840865 := by
  decide +kernel
/-- Cell 8 at j = 3747: u = 419 + 3747*512 = 1918883, B = 1105276690, arrivals 138/211. -/
theorem cell8_arrivals :
    iter 138 1105276690 = 1 ∧ iter 211 9947490209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1105276690 ↔ P 9947490209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1105276690 ≠ iter k 9947490209 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3747: u = 675 + 3747*1024 = 3837603, B = 2210459410, arrivals 166/185. -/
theorem cell9_arrivals :
    iter 166 2210459410 = 1 ∧ iter 185 19894134689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2210459410 ↔ P 19894134689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2210459410 ≠ iter k 19894134689 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3747: u = 163 + 3747*2048 = 7674019, B = 4420235026, arrivals 159/194. -/
theorem cell10_arrivals :
    iter 159 4420235026 = 1 ∧ iter 194 39782115233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4420235026 ↔ P 39782115233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4420235026 ≠ iter k 39782115233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3747: u = 1187 + 3747*4096 = 15348899, B = 8840965906, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 8840965906 = 1 ∧ iter 168 79568693153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8840965906 ↔ P 79568693153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 119757800. -/
theorem cell11_meet : iter 49 8840965906 = iter 49 79568693153 := by
  decide +kernel
/-- Cell 12 at j = 3747: u = 7331 + 3747*8192 = 30702755, B = 17684786962, arrivals 188/283. -/
theorem cell12_arrivals :
    iter 188 17684786962 = 1 ∧ iter 283 159163082657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17684786962 ↔ P 159163082657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17684786962 ≠ iter k 159163082657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3747: u = 3235 + 3747*16384 = 61394083, B = 35362991890, arrivals 146/178. -/
theorem cell13_arrivals :
    iter 146 35362991890 = 1 ∧ iter 178 318266927009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35362991890 ↔ P 318266927009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 35362991890 = iter 177 318266927009 := by
  decide +kernel
/-- Cell 14 at j = 3747: u = 11427 + 3747*32768 = 122793123, B = 70728838930, arrivals 190/147. -/
theorem cell14_arrivals :
    iter 190 70728838930 = 1 ∧ iter 147 636559550369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70728838930 ↔ P 636559550369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70728838930 ≠ iter k 636559550369 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3747: u = 27811 + 3747*131072 = 491154595, B = 282905046802, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 282905046802 = 1 ∧ iter 149 2546145421217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282905046802 ↔ P 2546145421217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 840131237. -/
theorem cell16_meet : iter 29 282905046802 = iter 29 2546145421217 := by
  decide +kernel
/-- Cell 17 at j = 3747: u = 224419 + 3747*262144 = 982477987, B = 565907320594, arrivals 136/136. -/
theorem cell17_arrivals :
    iter 136 565907320594 = 1 ∧ iter 136 5093165885345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565907320594 ↔ P 5093165885345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 81, value 11711. -/
theorem cell17_meet : iter 81 565907320594 = iter 81 5093165885345 := by
  decide +kernel
/-- Cell 18 at j = 3747: u = 93347 + 3747*524288 = 1964600483, B = 1131609878290, arrivals 194/324. -/
theorem cell18_arrivals :
    iter 194 1131609878290 = 1 ∧ iter 324 10184488904609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131609878290 ↔ P 10184488904609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 323, value 2. -/
theorem cell18_meet : iter 323 1131609878290 = iter 323 10184488904609 := by
  decide +kernel
/-- Cell 28 at j = 3747: u = 409824419 + 3747*452984832 = 1697743989923, B = 977900538195730, arrivals 240/264. -/
theorem cell28_arrivals :
    iter 240 977900538195730 = 1 ∧ iter 264 8801104843761569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977900538195730 ↔ P 8801104843761569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 263, value 2. -/
theorem cell28_meet : iter 263 977900538195730 = iter 263 8801104843761569 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3747: [1, 2, 5, 8, 9, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8633746 ≠ iter k 77703713 ∧
    iter k 17270290 ≠ iter k 155432609 ∧
    iter k 138131218 ≠ iter k 1243180961 ∧
    iter k 1105276690 ≠ iter k 9947490209 ∧
    iter k 2210459410 ≠ iter k 19894134689 ∧
    iter k 4420235026 ≠ iter k 39782115233 ∧
    iter k 17684786962 ≠ iter k 159163082657 ∧
    iter k 70728838930 ≠ iter k 636559550369 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3747

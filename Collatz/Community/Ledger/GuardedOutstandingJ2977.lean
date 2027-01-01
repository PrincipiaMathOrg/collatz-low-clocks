set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2977.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2977, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2977 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2977.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2977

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










/-- Cell 0 at j = 2977: u = 0 + 2977*2 = 5954, B = 3429586, arrivals 87/228. -/
theorem cell0_arrivals :
    iter 87 3429586 = 1 ∧ iter 228 30866273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3429586 ↔ P 30866273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3429586 ≠ iter k 30866273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2977: u = 1 + 2977*4 = 11909, B = 6859666, arrivals 118/210. -/
theorem cell1_arrivals :
    iter 118 6859666 = 1 ∧ iter 210 61736993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6859666 ↔ P 61736993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 209, value 2. -/
theorem cell1_meet : iter 209 6859666 = iter 209 61736993 := by
  decide +kernel
/-- Cell 2 at j = 2977: u = 7 + 2977*8 = 23823, B = 13722130, arrivals 57/127. -/
theorem cell2_arrivals :
    iter 57 13722130 = 1 ∧ iter 127 123499169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13722130 ↔ P 123499169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13722130 = iter 126 123499169 := by
  decide +kernel
/-- Cell 3 at j = 2977: u = 11 + 2977*16 = 47643, B = 27442450, arrivals 147/166. -/
theorem cell3_arrivals :
    iter 147 27442450 = 1 ∧ iter 166 246982049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27442450 ↔ P 246982049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27442450 ≠ iter k 246982049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2977: u = 19 + 2977*32 = 95283, B = 54883090, arrivals 148/129. -/
theorem cell4_arrivals :
    iter 148 54883090 = 1 ∧ iter 129 493947809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54883090 ↔ P 493947809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54883090 ≠ iter k 493947809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2977: u = 3 + 2977*64 = 190531, B = 109745938, arrivals 187/214. -/
theorem cell5_arrivals :
    iter 187 109745938 = 1 ∧ iter 214 987713441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109745938 ↔ P 987713441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 109745938 ≠ iter k 987713441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2977: u = 99 + 2977*128 = 381155, B = 219545362, arrivals 150/131. -/
theorem cell6_arrivals :
    iter 150 219545362 = 1 ∧ iter 131 1975908257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219545362 ↔ P 1975908257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 219545362 ≠ iter k 1975908257 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2977: u = 35 + 2977*256 = 762147, B = 438996754, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 438996754 = 1 ∧ iter 94 3950970785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438996754 ↔ P 3950970785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 65923868. -/
theorem cell7_meet : iter 17 438996754 = iter 17 3950970785 := by
  decide +kernel
/-- Cell 8 at j = 2977: u = 419 + 2977*512 = 1524643, B = 878194450, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 878194450 = 1 ∧ iter 133 7903750049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878194450 ↔ P 7903750049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 111271988. -/
theorem cell8_meet : iter 22 878194450 = iter 22 7903750049 := by
  decide +kernel
/-- Cell 9 at j = 2977: u = 675 + 2977*1024 = 3049123, B = 1756294930, arrivals 191/134. -/
theorem cell9_arrivals :
    iter 191 1756294930 = 1 ∧ iter 134 15806654369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1756294930 ↔ P 15806654369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1756294930 ≠ iter k 15806654369 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2977: u = 163 + 2977*2048 = 6097059, B = 3511906066, arrivals 65/192. -/
theorem cell10_arrivals :
    iter 65 3511906066 = 1 ∧ iter 192 31607154593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3511906066 ↔ P 31607154593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3511906066 ≠ iter k 31607154593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2977: u = 1187 + 2977*4096 = 12194979, B = 7024307986, arrivals 166/136. -/
theorem cell11_arrivals :
    iter 166 7024307986 = 1 ∧ iter 136 63218771873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7024307986 ↔ P 63218771873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 7024307986 = iter 165 63218771873 := by
  decide +kernel
/-- Cell 12 at j = 2977: u = 7331 + 2977*8192 = 24394915, B = 14051471122, arrivals 232/240. -/
theorem cell12_arrivals :
    iter 232 14051471122 = 1 ∧ iter 240 126463240097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14051471122 ↔ P 126463240097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 239, value 2. -/
theorem cell12_meet : iter 239 14051471122 = iter 239 126463240097 := by
  decide +kernel
/-- Cell 13 at j = 2977: u = 3235 + 2977*16384 = 48778403, B = 28096360210, arrivals 165/168. -/
theorem cell13_arrivals :
    iter 165 28096360210 = 1 ∧ iter 168 252867241889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28096360210 ↔ P 252867241889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28096360210 ≠ iter k 252867241889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2977: u = 11427 + 2977*32768 = 97561763, B = 56195575570, arrivals 177/169. -/
theorem cell14_arrivals :
    iter 177 56195575570 = 1 ∧ iter 169 505760180129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56195575570 ↔ P 505760180129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 56195575570 = iter 176 505760180129 := by
  decide +kernel
/-- Cell 16 at j = 2977: u = 27811 + 2977*131072 = 390229155, B = 224771993362, arrivals 244/171. -/
theorem cell16_arrivals :
    iter 244 224771993362 = 1 ∧ iter 171 2022947940257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224771993362 ↔ P 2022947940257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 224771993362 ≠ iter k 2022947940257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2977: u = 224419 + 2977*262144 = 780627107, B = 449641213714, arrivals 142/172. -/
theorem cell17_arrivals :
    iter 142 449641213714 = 1 ∧ iter 172 4046770923425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449641213714 ↔ P 4046770923425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 449641213714 = iter 171 4046770923425 := by
  decide +kernel
/-- Cell 18 at j = 2977: u = 93347 + 2977*524288 = 1560898723, B = 899077664530, arrivals 143/170. -/
theorem cell18_arrivals :
    iter 143 899077664530 = 1 ∧ iter 170 8091698980769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899077664530 ↔ P 8091698980769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 899077664530 ≠ iter k 8091698980769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2977: u = 409824419 + 2977*452984832 = 1348945669283, B = 776992705507090, arrivals 148/232. -/
theorem cell28_arrivals :
    iter 148 776992705507090 = 1 ∧ iter 232 6992934349563809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776992705507090 ↔ P 6992934349563809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 776992705507090 = iter 231 6992934349563809 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2977: [0, 3, 4, 5, 6, 9, 10, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3429586 ≠ iter k 30866273 ∧
    iter k 27442450 ≠ iter k 246982049 ∧
    iter k 54883090 ≠ iter k 493947809 ∧
    iter k 109745938 ≠ iter k 987713441 ∧
    iter k 219545362 ≠ iter k 1975908257 ∧
    iter k 1756294930 ≠ iter k 15806654369 ∧
    iter k 3511906066 ≠ iter k 31607154593 ∧
    iter k 28096360210 ≠ iter k 252867241889 ∧
    iter k 224771993362 ≠ iter k 2022947940257 ∧
    iter k 899077664530 ≠ iter k 8091698980769 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2977

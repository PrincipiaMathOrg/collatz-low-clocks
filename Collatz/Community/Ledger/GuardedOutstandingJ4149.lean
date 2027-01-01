set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4149.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4149, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4149 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4149.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4149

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










/-- Cell 0 at j = 4149: u = 0 + 4149*2 = 8298, B = 4779730, arrivals 154/127. -/
theorem cell0_arrivals :
    iter 154 4779730 = 1 ∧ iter 127 43017569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4779730 ↔ P 43017569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4779730 ≠ iter k 43017569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4149: u = 1 + 4149*4 = 16597, B = 9559954, arrivals 155/128. -/
theorem cell1_arrivals :
    iter 155 9559954 = 1 ∧ iter 128 86039585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9559954 ↔ P 86039585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9559954 ≠ iter k 86039585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4149: u = 7 + 4149*8 = 33199, B = 19122706, arrivals 156/156. -/
theorem cell2_arrivals :
    iter 156 19122706 = 1 ∧ iter 156 172104353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19122706 ↔ P 172104353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 56, value 54641. -/
theorem cell2_meet : iter 56 19122706 = iter 56 172104353 := by
  decide +kernel
/-- Cell 3 at j = 4149: u = 11 + 4149*16 = 66395, B = 38243602, arrivals 130/73. -/
theorem cell3_arrivals :
    iter 130 38243602 = 1 ∧ iter 73 344192417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38243602 ↔ P 344192417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38243602 ≠ iter k 344192417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4149: u = 19 + 4149*32 = 132787, B = 76485394, arrivals 215/158. -/
theorem cell4_arrivals :
    iter 215 76485394 = 1 ∧ iter 158 688368545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76485394 ↔ P 688368545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76485394 ≠ iter k 688368545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4149: u = 3 + 4149*64 = 265539, B = 152950546, arrivals 178/178. -/
theorem cell5_arrivals :
    iter 178 152950546 = 1 ∧ iter 178 1376554913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152950546 ↔ P 1376554913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 80, value 13844. -/
theorem cell5_meet : iter 80 152950546 = iter 80 1376554913 := by
  decide +kernel
/-- Cell 6 at j = 4149: u = 99 + 4149*128 = 531171, B = 305954578, arrivals 225/179. -/
theorem cell6_arrivals :
    iter 225 305954578 = 1 ∧ iter 179 2753591201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305954578 ↔ P 2753591201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 224, value 2. -/
theorem cell6_meet : iter 224 305954578 = iter 224 2753591201 := by
  decide +kernel
/-- Cell 7 at j = 4149: u = 35 + 4149*256 = 1062179, B = 611815186, arrivals 161/134. -/
theorem cell7_arrivals :
    iter 161 611815186 = 1 ∧ iter 134 5506336673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611815186 ↔ P 5506336673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 611815186 ≠ iter k 5506336673 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4149: u = 419 + 4149*512 = 2124707, B = 1223831314, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 1223831314 = 1 ∧ iter 143 11014481825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1223831314 ↔ P 11014481825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 84, value 62309. -/
theorem cell8_meet : iter 84 1223831314 = iter 84 11014481825 := by
  decide +kernel
/-- Cell 9 at j = 4149: u = 675 + 4149*1024 = 4249251, B = 2447568658, arrivals 136/163. -/
theorem cell9_arrivals :
    iter 136 2447568658 = 1 ∧ iter 163 22028117921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2447568658 ↔ P 22028117921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2447568658 ≠ iter k 22028117921 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4149: u = 163 + 4149*2048 = 8497315, B = 4894453522, arrivals 164/267. -/
theorem cell10_arrivals :
    iter 164 4894453522 = 1 ∧ iter 267 44050081697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4894453522 ↔ P 44050081697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4894453522 ≠ iter k 44050081697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4149: u = 1187 + 4149*4096 = 16995491, B = 9789402898, arrivals 138/165. -/
theorem cell11_arrivals :
    iter 138 9789402898 = 1 ∧ iter 165 88104626081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9789402898 ↔ P 88104626081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9789402898 ≠ iter k 88104626081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4149: u = 7331 + 4149*8192 = 33995939, B = 19581660946, arrivals 128/139. -/
theorem cell12_arrivals :
    iter 128 19581660946 = 1 ∧ iter 139 176234948513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19581660946 ↔ P 176234948513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19581660946 ≠ iter k 176234948513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4149: u = 3235 + 4149*16384 = 67980451, B = 39156739858, arrivals 167/140. -/
theorem cell13_arrivals :
    iter 167 39156739858 = 1 ∧ iter 140 352410658721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39156739858 ↔ P 352410658721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39156739858 ≠ iter k 352410658721 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4149: u = 11427 + 4149*32768 = 135965859, B = 78316334866, arrivals 233/149. -/
theorem cell14_arrivals :
    iter 233 78316334866 = 1 ∧ iter 149 704847013793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78316334866 ↔ P 704847013793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 78316334866 = iter 232 704847013793 := by
  decide +kernel
/-- Cell 16 at j = 4149: u = 27811 + 4149*131072 = 543845539, B = 313255030546, arrivals 151/235. -/
theorem cell16_arrivals :
    iter 151 313255030546 = 1 ∧ iter 235 2819295274913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313255030546 ↔ P 2819295274913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 234, value 2. -/
theorem cell16_meet : iter 234 313255030546 = iter 234 2819295274913 := by
  decide +kernel
/-- Cell 17 at j = 4149: u = 224419 + 4149*262144 = 1087859875, B = 626607288082, arrivals 236/274. -/
theorem cell17_arrivals :
    iter 236 626607288082 = 1 ∧ iter 274 5639465592737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626607288082 ↔ P 5639465592737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 273, value 2. -/
theorem cell17_meet : iter 273 626607288082 = iter 273 5639465592737 := by
  decide +kernel
/-- Cell 18 at j = 4149: u = 93347 + 4149*524288 = 2175364259, B = 1253009813266, arrivals 153/167. -/
theorem cell18_arrivals :
    iter 153 1253009813266 = 1 ∧ iter 167 11277088319393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1253009813266 ↔ P 11277088319393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1253009813266 = iter 166 11277088319393 := by
  decide +kernel
/-- Cell 28 at j = 4149: u = 409824419 + 4149*452984832 = 1879843892387, B = 1082790082014994, arrivals 196/123. -/
theorem cell28_arrivals :
    iter 196 1082790082014994 = 1 ∧ iter 123 9745110738134945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082790082014994 ↔ P 9745110738134945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1082790082014994 ≠ iter k 9745110738134945 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 4149: [0, 1, 3, 4, 7, 9, 10, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4779730 ≠ iter k 43017569 ∧
    iter k 9559954 ≠ iter k 86039585 ∧
    iter k 38243602 ≠ iter k 344192417 ∧
    iter k 76485394 ≠ iter k 688368545 ∧
    iter k 611815186 ≠ iter k 5506336673 ∧
    iter k 2447568658 ≠ iter k 22028117921 ∧
    iter k 4894453522 ≠ iter k 44050081697 ∧
    iter k 9789402898 ≠ iter k 88104626081 ∧
    iter k 19581660946 ≠ iter k 176234948513 ∧
    iter k 39156739858 ≠ iter k 352410658721 ∧
    iter k 1082790082014994 ≠ iter k 9745110738134945 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4149

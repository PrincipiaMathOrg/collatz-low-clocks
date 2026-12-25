set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 957.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 957, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 957 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 957.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ957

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










/-- Cell 0 at j = 957: u = 0 + 957*2 = 1914, B = 1102546, arrivals 117/98. -/
theorem cell0_arrivals :
    iter 117 1102546 = 1 ∧ iter 98 9922913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102546 ↔ P 9922913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1102546 ≠ iter k 9922913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 957: u = 1 + 957*4 = 3829, B = 2205586, arrivals 118/183. -/
theorem cell1_arrivals :
    iter 118 2205586 = 1 ∧ iter 183 19850273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2205586 ↔ P 19850273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2205586 ≠ iter k 19850273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 957: u = 7 + 957*8 = 7663, B = 4413970, arrivals 54/100. -/
theorem cell2_arrivals :
    iter 54 4413970 = 1 ∧ iter 100 39725729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4413970 ↔ P 39725729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 4413970 = iter 99 39725729 := by
  decide +kernel
/-- Cell 3 at j = 957: u = 11 + 957*16 = 15323, B = 8826130, arrivals 120/120. -/
theorem cell3_arrivals :
    iter 120 8826130 = 1 ∧ iter 120 79435169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8826130 ↔ P 79435169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 20. -/
theorem cell3_meet : iter 114 8826130 = iter 114 79435169 := by
  decide +kernel
/-- Cell 4 at j = 957: u = 19 + 957*32 = 30643, B = 17650450, arrivals 159/102. -/
theorem cell4_arrivals :
    iter 159 17650450 = 1 ∧ iter 102 158854049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17650450 ↔ P 158854049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17650450 ≠ iter k 158854049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 957: u = 3 + 957*64 = 61251, B = 35280658, arrivals 84/168. -/
theorem cell5_arrivals :
    iter 84 35280658 = 1 ∧ iter 168 317525921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35280658 ↔ P 317525921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 35280658 = iter 167 317525921 := by
  decide +kernel
/-- Cell 6 at j = 957: u = 99 + 957*128 = 122595, B = 70614802, arrivals 123/131. -/
theorem cell6_arrivals :
    iter 123 70614802 = 1 ∧ iter 131 635533217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70614802 ↔ P 635533217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 70614802 = iter 130 635533217 := by
  decide +kernel
/-- Cell 7 at j = 957: u = 35 + 957*256 = 245027, B = 141135634, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 141135634 = 1 ∧ iter 116 1270220705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141135634 ↔ P 1270220705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 2980442. -/
theorem cell7_meet : iter 23 141135634 = iter 23 1270220705 := by
  decide +kernel
/-- Cell 8 at j = 957: u = 419 + 957*512 = 490403, B = 282472210, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 282472210 = 1 ∧ iter 133 2542249889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282472210 ↔ P 2542249889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 62, value 113501. -/
theorem cell8_meet : iter 62 282472210 = iter 62 2542249889 := by
  decide +kernel
/-- Cell 9 at j = 957: u = 675 + 957*1024 = 980643, B = 564850450, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 564850450 = 1 ∧ iter 107 5083654049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564850450 ↔ P 5083654049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 4473101. -/
theorem cell9_meet : iter 26 564850450 = iter 26 5083654049 := by
  decide +kernel
/-- Cell 10 at j = 957: u = 163 + 957*2048 = 1960099, B = 1129017106, arrivals 108/111. -/
theorem cell10_arrivals :
    iter 108 1129017106 = 1 ∧ iter 111 10161153953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1129017106 ↔ P 10161153953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1129017106 ≠ iter k 10161153953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 957: u = 1187 + 957*4096 = 3921059, B = 2258530066, arrivals 112/109. -/
theorem cell11_arrivals :
    iter 112 2258530066 = 1 ∧ iter 109 20326770593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2258530066 ↔ P 20326770593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2258530066 ≠ iter k 20326770593 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 957: u = 7331 + 957*8192 = 7847075, B = 4519915282, arrivals 110/137. -/
theorem cell12_arrivals :
    iter 110 4519915282 = 1 ∧ iter 137 40679237537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4519915282 ↔ P 40679237537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4519915282 ≠ iter k 40679237537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 957: u = 3235 + 957*16384 = 15682723, B = 9033248530, arrivals 195/195. -/
theorem cell13_arrivals :
    iter 195 9033248530 = 1 ∧ iter 195 81299236769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9033248530 ↔ P 81299236769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 2584001. -/
theorem cell13_meet : iter 72 9033248530 = iter 72 81299236769 := by
  decide +kernel
/-- Cell 14 at j = 957: u = 11427 + 957*32768 = 31370403, B = 18069352210, arrivals 215/188. -/
theorem cell14_arrivals :
    iter 215 18069352210 = 1 ∧ iter 188 162624169889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18069352210 ↔ P 162624169889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18069352210 ≠ iter k 162624169889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 957: u = 27811 + 957*131072 = 125463715, B = 72267099922, arrivals 114/163. -/
theorem cell16_arrivals :
    iter 114 72267099922 = 1 ∧ iter 163 650403899297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72267099922 ↔ P 650403899297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 72267099922 ≠ iter k 650403899297 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 957: u = 224419 + 957*262144 = 251096227, B = 144631426834, arrivals 142/142. -/
theorem cell17_arrivals :
    iter 142 144631426834 = 1 ∧ iter 142 1301682841505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144631426834 ↔ P 1301682841505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 107, value 641. -/
theorem cell17_meet : iter 107 144631426834 = iter 107 1301682841505 := by
  decide +kernel
/-- Cell 18 at j = 957: u = 93347 + 957*524288 = 501836963, B = 289058090770, arrivals 192/173. -/
theorem cell18_arrivals :
    iter 192 289058090770 = 1 ∧ iter 173 2601522816929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289058090770 ↔ P 2601522816929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 289058090770 ≠ iter k 2601522816929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 957: u = 409824419 + 957*452984832 = 433916308643, B = 249935793778450, arrivals 270/270. -/
theorem cell28_arrivals :
    iter 270 249935793778450 = 1 ∧ iter 270 2249422144006049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249935793778450 ↔ P 2249422144006049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 103, value 4299400604. -/
theorem cell28_meet : iter 103 249935793778450 = iter 103 2249422144006049 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 957: [0, 1, 4, 10, 11, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1102546 ≠ iter k 9922913 ∧
    iter k 2205586 ≠ iter k 19850273 ∧
    iter k 17650450 ≠ iter k 158854049 ∧
    iter k 1129017106 ≠ iter k 10161153953 ∧
    iter k 2258530066 ≠ iter k 20326770593 ∧
    iter k 4519915282 ≠ iter k 40679237537 ∧
    iter k 18069352210 ≠ iter k 162624169889 ∧
    iter k 72267099922 ≠ iter k 650403899297 ∧
    iter k 289058090770 ≠ iter k 2601522816929 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ957

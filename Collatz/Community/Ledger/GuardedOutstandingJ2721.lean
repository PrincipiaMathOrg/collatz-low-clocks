set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2721.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2721, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2721 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2721.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2721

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










/-- Cell 0 at j = 2721: u = 0 + 2721*2 = 5442, B = 3134674, arrivals 90/90. -/
theorem cell0_arrivals :
    iter 90 3134674 = 1 ∧ iter 90 28212065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3134674 ↔ P 28212065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 49, value 42464. -/
theorem cell0_meet : iter 49 3134674 = iter 49 28212065 := by
  decide +kernel
/-- Cell 1 at j = 2721: u = 1 + 2721*4 = 10885, B = 6269842, arrivals 91/91. -/
theorem cell1_arrivals :
    iter 91 6269842 = 1 ∧ iter 91 56428577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6269842 ↔ P 56428577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 38. -/
theorem cell1_meet : iter 76 6269842 = iter 76 56428577 := by
  decide +kernel
/-- Cell 2 at j = 2721: u = 7 + 2721*8 = 21775, B = 12542482, arrivals 176/119. -/
theorem cell2_arrivals :
    iter 176 12542482 = 1 ∧ iter 119 112882337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12542482 ↔ P 112882337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12542482 ≠ iter k 112882337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2721: u = 11 + 2721*16 = 43547, B = 25083154, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 25083154 = 1 ∧ iter 93 225748385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25083154 ↔ P 225748385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 78, value 38. -/
theorem cell3_meet : iter 78 25083154 = iter 78 225748385 := by
  decide +kernel
/-- Cell 4 at j = 2721: u = 19 + 2721*32 = 87091, B = 50164498, arrivals 151/143. -/
theorem cell4_arrivals :
    iter 151 50164498 = 1 ∧ iter 143 451480481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50164498 ↔ P 451480481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 50164498 = iter 150 451480481 := by
  decide +kernel
/-- Cell 5 at j = 2721: u = 3 + 2721*64 = 174147, B = 100308754, arrivals 198/198. -/
theorem cell5_arrivals :
    iter 198 100308754 = 1 ∧ iter 198 902778785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100308754 ↔ P 902778785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 81, value 13619. -/
theorem cell5_meet : iter 81 100308754 = iter 81 902778785 := by
  decide +kernel
/-- Cell 6 at j = 2721: u = 99 + 2721*128 = 348387, B = 200670994, arrivals 218/218. -/
theorem cell6_arrivals :
    iter 218 200670994 = 1 ∧ iter 218 1806038945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200670994 ↔ P 1806038945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 95564. -/
theorem cell6_meet : iter 57 200670994 = iter 57 1806038945 := by
  decide +kernel
/-- Cell 7 at j = 2721: u = 35 + 2721*256 = 696611, B = 401248018, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 401248018 = 1 ∧ iter 162 3611232161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401248018 ↔ P 3611232161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 60255164. -/
theorem cell7_meet : iter 17 401248018 = iter 17 3611232161 := by
  decide +kernel
/-- Cell 8 at j = 2721: u = 419 + 2721*512 = 1393571, B = 802696978, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 802696978 = 1 ∧ iter 147 7224272801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802696978 ↔ P 7224272801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 101706050. -/
theorem cell8_meet : iter 22 802696978 = iter 22 7224272801 := by
  decide +kernel
/-- Cell 9 at j = 2721: u = 675 + 2721*1024 = 2786979, B = 1605299986, arrivals 113/99. -/
theorem cell9_arrivals :
    iter 113 1605299986 = 1 ∧ iter 99 14447699873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1605299986 ↔ P 14447699873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 2. -/
theorem cell9_meet : iter 112 1605299986 = iter 112 14447699873 := by
  decide +kernel
/-- Cell 10 at j = 2721: u = 163 + 2721*2048 = 5572771, B = 3209916178, arrivals 184/249. -/
theorem cell10_arrivals :
    iter 184 3209916178 = 1 ∧ iter 249 28889245601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3209916178 ↔ P 28889245601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3209916178 ≠ iter k 28889245601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2721: u = 1187 + 2721*4096 = 11146403, B = 6420328210, arrivals 131/131. -/
theorem cell11_arrivals :
    iter 131 6420328210 = 1 ∧ iter 131 57782953889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6420328210 ↔ P 57782953889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 64348355. -/
theorem cell11_meet : iter 32 6420328210 = iter 32 57782953889 := by
  decide +kernel
/-- Cell 12 at j = 2721: u = 7331 + 2721*8192 = 22297763, B = 12843511570, arrivals 102/159. -/
theorem cell12_arrivals :
    iter 102 12843511570 = 1 ∧ iter 159 115591604129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12843511570 ↔ P 115591604129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12843511570 ≠ iter k 115591604129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2721: u = 3235 + 2721*16384 = 44584099, B = 25680441106, arrivals 152/152. -/
theorem cell13_arrivals :
    iter 152 25680441106 = 1 ∧ iter 152 231123969953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25680441106 ↔ P 231123969953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 278603570. -/
theorem cell13_meet : iter 62 25680441106 = iter 62 231123969953 := by
  decide +kernel
/-- Cell 14 at j = 2721: u = 11427 + 2721*32768 = 89173155, B = 51363737362, arrivals 215/150. -/
theorem cell14_arrivals :
    iter 215 51363737362 = 1 ∧ iter 150 462273636257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51363737362 ↔ P 462273636257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51363737362 ≠ iter k 462273636257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2721: u = 27811 + 2721*131072 = 356674723, B = 205444640530, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 205444640530 = 1 ∧ iter 163 1849001764769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205444640530 ↔ P 1849001764769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 1610480. -/
theorem cell16_meet : iter 55 205444640530 = iter 55 1849001764769 := by
  decide +kernel
/-- Cell 17 at j = 2721: u = 224419 + 2721*262144 = 713518243, B = 410986508050, arrivals 121/191. -/
theorem cell17_arrivals :
    iter 121 410986508050 = 1 ∧ iter 191 3698878572449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410986508050 ↔ P 3698878572449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 410986508050 = iter 190 3698878572449 := by
  decide +kernel
/-- Cell 18 at j = 2721: u = 93347 + 2721*524288 = 1426680995, B = 821768253202, arrivals 165/154. -/
theorem cell18_arrivals :
    iter 165 821768253202 = 1 ∧ iter 154 7395914278817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821768253202 ↔ P 7395914278817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 821768253202 ≠ iter k 7395914278817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2721: u = 409824419 + 2721*452984832 = 1232981552291, B = 710197374119698, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 710197374119698 = 1 ∧ iter 197 6391776367077281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710197374119698 ↔ P 6391776367077281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 179, value 101. -/
theorem cell28_meet : iter 179 710197374119698 = iter 179 6391776367077281 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2721: [2, 10, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12542482 ≠ iter k 112882337 ∧
    iter k 3209916178 ≠ iter k 28889245601 ∧
    iter k 12843511570 ≠ iter k 115591604129 ∧
    iter k 51363737362 ≠ iter k 462273636257 ∧
    iter k 821768253202 ≠ iter k 7395914278817 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2721

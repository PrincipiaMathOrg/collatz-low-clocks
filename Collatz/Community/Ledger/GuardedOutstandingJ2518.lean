set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2518.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2518, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2518 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2518.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2518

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










/-- Cell 0 at j = 2518: u = 0 + 2518*2 = 5036, B = 2900818, arrivals 74/177. -/
theorem cell0_arrivals :
    iter 74 2900818 = 1 ∧ iter 177 26107361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2900818 ↔ P 26107361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2900818 ≠ iter k 26107361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2518: u = 1 + 2518*4 = 10073, B = 5802130, arrivals 140/140. -/
theorem cell1_arrivals :
    iter 140 5802130 = 1 ∧ iter 140 52219169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5802130 ↔ P 52219169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 1306955. -/
theorem cell1_meet : iter 18 5802130 = iter 18 52219169 := by
  decide +kernel
/-- Cell 2 at j = 2518: u = 7 + 2518*8 = 20151, B = 11607058, arrivals 141/187. -/
theorem cell2_arrivals :
    iter 141 11607058 = 1 ∧ iter 187 104463521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11607058 ↔ P 104463521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 186, value 2. -/
theorem cell2_meet : iter 186 11607058 = iter 186 104463521 := by
  decide +kernel
/-- Cell 3 at j = 2518: u = 11 + 2518*16 = 40299, B = 23212306, arrivals 142/123. -/
theorem cell3_arrivals :
    iter 142 23212306 = 1 ∧ iter 123 208910753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23212306 ↔ P 208910753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23212306 ≠ iter k 208910753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2518: u = 19 + 2518*32 = 80595, B = 46422802, arrivals 86/105. -/
theorem cell4_arrivals :
    iter 86 46422802 = 1 ∧ iter 105 417805217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46422802 ↔ P 417805217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46422802 ≠ iter k 417805217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2518: u = 3 + 2518*64 = 161155, B = 92825362, arrivals 182/182. -/
theorem cell5_arrivals :
    iter 182 92825362 = 1 ∧ iter 182 835428257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92825362 ↔ P 835428257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 1653959. -/
theorem cell5_meet : iter 28 92825362 = iter 28 835428257 := by
  decide +kernel
/-- Cell 6 at j = 2518: u = 99 + 2518*128 = 322403, B = 185704210, arrivals 126/191. -/
theorem cell6_arrivals :
    iter 126 185704210 = 1 ∧ iter 191 1671337889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185704210 ↔ P 1671337889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 185704210 ≠ iter k 1671337889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2518: u = 35 + 2518*256 = 644643, B = 371314450, arrivals 268/73. -/
theorem cell7_arrivals :
    iter 268 371314450 = 1 ∧ iter 73 3341830049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371314450 ↔ P 3341830049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 371314450 ≠ iter k 3341830049 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2518: u = 419 + 2518*512 = 1289635, B = 742829842, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 742829842 = 1 ∧ iter 128 6685468577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742829842 ↔ P 6685468577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 113, value 38. -/
theorem cell8_meet : iter 113 742829842 = iter 113 6685468577 := by
  decide +kernel
/-- Cell 9 at j = 2518: u = 675 + 2518*1024 = 2579107, B = 1485565714, arrivals 129/94. -/
theorem cell9_arrivals :
    iter 129 1485565714 = 1 ∧ iter 94 13370091425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1485565714 ↔ P 13370091425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1485565714 ≠ iter k 13370091425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2518: u = 163 + 2518*2048 = 5157027, B = 2970447634, arrivals 130/168. -/
theorem cell10_arrivals :
    iter 130 2970447634 = 1 ∧ iter 168 26734028705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2970447634 ↔ P 26734028705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 2970447634 = iter 167 26734028705 := by
  decide +kernel
/-- Cell 11 at j = 2518: u = 1187 + 2518*4096 = 10314915, B = 5941391122, arrivals 150/169. -/
theorem cell11_arrivals :
    iter 150 5941391122 = 1 ∧ iter 169 53472520097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5941391122 ↔ P 53472520097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5941391122 ≠ iter k 53472520097 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2518: u = 7331 + 2518*8192 = 20634787, B = 11885637394, arrivals 151/208. -/
theorem cell12_arrivals :
    iter 151 11885637394 = 1 ∧ iter 208 106970736545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11885637394 ↔ P 106970736545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11885637394 ≠ iter k 106970736545 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2518: u = 3235 + 2518*16384 = 41258147, B = 23764692754, arrivals 133/136. -/
theorem cell13_arrivals :
    iter 133 23764692754 = 1 ∧ iter 136 213882234785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23764692754 ↔ P 213882234785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23764692754 ≠ iter k 213882234785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2518: u = 11427 + 2518*32768 = 82521251, B = 47532240658, arrivals 115/199. -/
theorem cell14_arrivals :
    iter 115 47532240658 = 1 ∧ iter 199 427790165921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47532240658 ↔ P 427790165921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 47532240658 = iter 198 427790165921 := by
  decide +kernel
/-- Cell 16 at j = 2518: u = 27811 + 2518*131072 = 330067107, B = 190118653714, arrivals 212/136. -/
theorem cell16_arrivals :
    iter 212 190118653714 = 1 ∧ iter 136 1711067883425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190118653714 ↔ P 1711067883425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 211, value 2. -/
theorem cell16_meet : iter 211 190118653714 = iter 211 1711067883425 := by
  decide +kernel
/-- Cell 17 at j = 2518: u = 224419 + 2518*262144 = 660303011, B = 380334534418, arrivals 213/213. -/
theorem cell17_arrivals :
    iter 213 380334534418 = 1 ∧ iter 213 3423010809761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380334534418 ↔ P 3423010809761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 79, value 849971. -/
theorem cell17_meet : iter 79 380334534418 = iter 79 3423010809761 := by
  decide +kernel
/-- Cell 18 at j = 2518: u = 93347 + 2518*524288 = 1320250531, B = 760464305938, arrivals 195/214. -/
theorem cell18_arrivals :
    iter 195 760464305938 = 1 ∧ iter 214 6844178753441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760464305938 ↔ P 6844178753441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 760464305938 ≠ iter k 6844178753441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2518: u = 409824419 + 2518*452984832 = 1141025631395, B = 657230763683602, arrivals 143/284. -/
theorem cell28_arrivals :
    iter 143 657230763683602 = 1 ∧ iter 284 5915076873152417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657230763683602 ↔ P 5915076873152417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 657230763683602 ≠ iter k 5915076873152417 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2518: [0, 3, 4, 6, 7, 9, 11, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2900818 ≠ iter k 26107361 ∧
    iter k 23212306 ≠ iter k 208910753 ∧
    iter k 46422802 ≠ iter k 417805217 ∧
    iter k 185704210 ≠ iter k 1671337889 ∧
    iter k 371314450 ≠ iter k 3341830049 ∧
    iter k 1485565714 ≠ iter k 13370091425 ∧
    iter k 5941391122 ≠ iter k 53472520097 ∧
    iter k 11885637394 ≠ iter k 106970736545 ∧
    iter k 23764692754 ≠ iter k 213882234785 ∧
    iter k 760464305938 ≠ iter k 6844178753441 ∧
    iter k 657230763683602 ≠ iter k 5915076873152417 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2518

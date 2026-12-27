set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3391.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3391, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3391 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3391.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3391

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










/-- Cell 0 at j = 3391: u = 0 + 3391*2 = 6782, B = 3906514, arrivals 122/122. -/
theorem cell0_arrivals :
    iter 122 3906514 = 1 ∧ iter 122 35158625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3906514 ↔ P 35158625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 835274. -/
theorem cell0_meet : iter 26 3906514 = iter 26 35158625 := by
  decide +kernel
/-- Cell 1 at j = 3391: u = 1 + 3391*4 = 13565, B = 7813522, arrivals 142/85. -/
theorem cell1_arrivals :
    iter 142 7813522 = 1 ∧ iter 85 70321697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7813522 ↔ P 70321697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7813522 ≠ iter k 70321697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3391: u = 7 + 3391*8 = 27135, B = 15629842, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 15629842 = 1 ∧ iter 86 140668577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15629842 ↔ P 140668577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 62732. -/
theorem cell2_meet : iter 46 15629842 = iter 46 140668577 := by
  decide +kernel
/-- Cell 3 at j = 3391: u = 11 + 3391*16 = 54267, B = 31257874, arrivals 87/163. -/
theorem cell3_arrivals :
    iter 87 31257874 = 1 ∧ iter 163 281320865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31257874 ↔ P 281320865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 31257874 = iter 162 281320865 := by
  decide +kernel
/-- Cell 4 at j = 3391: u = 19 + 3391*32 = 108531, B = 62513938, arrivals 164/172. -/
theorem cell4_arrivals :
    iter 164 62513938 = 1 ∧ iter 172 562625441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62513938 ↔ P 562625441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 62513938 = iter 171 562625441 := by
  decide +kernel
/-- Cell 5 at j = 3391: u = 3 + 3391*64 = 217027, B = 125007634, arrivals 92/108. -/
theorem cell5_arrivals :
    iter 92 125007634 = 1 ∧ iter 108 1125068705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125007634 ↔ P 1125068705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2. -/
theorem cell5_meet : iter 107 125007634 = iter 107 1125068705 := by
  decide +kernel
/-- Cell 6 at j = 3391: u = 99 + 3391*128 = 434147, B = 250068754, arrivals 166/93. -/
theorem cell6_arrivals :
    iter 166 250068754 = 1 ∧ iter 93 2250618785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250068754 ↔ P 2250618785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 250068754 ≠ iter k 2250618785 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3391: u = 35 + 3391*256 = 868131, B = 500043538, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 500043538 = 1 ∧ iter 110 4500391841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500043538 ↔ P 4500391841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 112636838. -/
theorem cell7_meet : iter 18 500043538 = iter 18 4500391841 := by
  decide +kernel
/-- Cell 8 at j = 3391: u = 419 + 3391*512 = 1736611, B = 1000288018, arrivals 195/92. -/
theorem cell8_arrivals :
    iter 195 1000288018 = 1 ∧ iter 92 9002592161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000288018 ↔ P 9002592161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1000288018 ≠ iter k 9002592161 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3391: u = 675 + 3391*1024 = 3473059, B = 2000482066, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 2000482066 = 1 ∧ iter 169 18004338593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2000482066 ↔ P 18004338593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 94, value 299. -/
theorem cell9_meet : iter 94 2000482066 = iter 94 18004338593 := by
  decide +kernel
/-- Cell 10 at j = 3391: u = 163 + 3391*2048 = 6944931, B = 4000280338, arrivals 235/235. -/
theorem cell10_arrivals :
    iter 235 4000280338 = 1 ∧ iter 235 36002523041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4000280338 ↔ P 36002523041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 97, value 489341. -/
theorem cell10_meet : iter 97 4000280338 = iter 97 36002523041 := by
  decide +kernel
/-- Cell 11 at j = 3391: u = 1187 + 3391*4096 = 13890723, B = 8001056530, arrivals 225/160. -/
theorem cell11_arrivals :
    iter 225 8001056530 = 1 ∧ iter 160 72009508769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8001056530 ↔ P 72009508769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8001056530 ≠ iter k 72009508769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3391: u = 7331 + 3391*8192 = 27786403, B = 16004968210, arrivals 96/199. -/
theorem cell12_arrivals :
    iter 96 16004968210 = 1 ∧ iter 199 144044713889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16004968210 ↔ P 144044713889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16004968210 ≠ iter k 144044713889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3391: u = 3235 + 3391*16384 = 55561379, B = 32003354386, arrivals 200/219. -/
theorem cell13_arrivals :
    iter 200 32003354386 = 1 ∧ iter 219 288030189473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32003354386 ↔ P 288030189473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32003354386 ≠ iter k 288030189473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3391: u = 11427 + 3391*32768 = 111127715, B = 64009563922, arrivals 117/228. -/
theorem cell14_arrivals :
    iter 117 64009563922 = 1 ∧ iter 228 576086075297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64009563922 ↔ P 576086075297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64009563922 ≠ iter k 576086075297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3391: u = 27811 + 3391*131072 = 444492963, B = 256027946770, arrivals 103/133. -/
theorem cell16_arrivals :
    iter 103 256027946770 = 1 ∧ iter 133 2304251520929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256027946770 ↔ P 2304251520929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 132, value 2. -/
theorem cell16_meet : iter 132 256027946770 = iter 132 2304251520929 := by
  decide +kernel
/-- Cell 17 at j = 3391: u = 224419 + 3391*262144 = 889154723, B = 512153120530, arrivals 120/204. -/
theorem cell17_arrivals :
    iter 120 512153120530 = 1 ∧ iter 204 4609378084769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512153120530 ↔ P 4609378084769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 512153120530 = iter 203 4609378084769 := by
  decide +kernel
/-- Cell 18 at j = 3391: u = 93347 + 3391*524288 = 1777953955, B = 1024101478162, arrivals 151/205. -/
theorem cell18_arrivals :
    iter 151 1024101478162 = 1 ∧ iter 205 9216913303457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024101478162 ↔ P 9216913303457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1024101478162 = iter 204 9216913303457 := by
  decide +kernel
/-- Cell 28 at j = 3391: u = 409824419 + 3391*452984832 = 1536481389731, B = 885013280485138, arrivals 156/156. -/
theorem cell28_arrivals :
    iter 156 885013280485138 = 1 ∧ iter 156 7965119524366241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885013280485138 ↔ P 7965119524366241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 3468807056. -/
theorem cell28_meet : iter 56 885013280485138 = iter 56 7965119524366241 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3391: [1, 6, 8, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7813522 ≠ iter k 70321697 ∧
    iter k 250068754 ≠ iter k 2250618785 ∧
    iter k 1000288018 ≠ iter k 9002592161 ∧
    iter k 8001056530 ≠ iter k 72009508769 ∧
    iter k 16004968210 ≠ iter k 144044713889 ∧
    iter k 32003354386 ≠ iter k 288030189473 ∧
    iter k 64009563922 ≠ iter k 576086075297 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3391

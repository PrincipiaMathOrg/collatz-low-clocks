set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 616.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 616, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 616 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 616.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ616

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










/-- Cell 0 at j = 616: u = 0 + 616*2 = 1232, B = 709714, arrivals 129/129. -/
theorem cell0_arrivals :
    iter 129 709714 = 1 ∧ iter 129 6387425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709714 ↔ P 6387425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 69, value 182. -/
theorem cell0_meet : iter 69 709714 = iter 69 6387425 := by
  decide +kernel
/-- Cell 1 at j = 616: u = 1 + 616*4 = 2465, B = 1419922, arrivals 84/84. -/
theorem cell1_arrivals :
    iter 84 1419922 = 1 ∧ iter 84 12779297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1419922 ↔ P 12779297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 89957. -/
theorem cell1_meet : iter 23 1419922 = iter 23 12779297 := by
  decide +kernel
/-- Cell 2 at j = 616: u = 7 + 616*8 = 4935, B = 2842642, arrivals 101/101. -/
theorem cell2_arrivals :
    iter 101 2842642 = 1 ∧ iter 101 25583777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2842642 ↔ P 25583777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 78, value 344. -/
theorem cell2_meet : iter 78 2842642 = iter 78 25583777 := by
  decide +kernel
/-- Cell 3 at j = 616: u = 11 + 616*16 = 9867, B = 5683474, arrivals 140/113. -/
theorem cell3_arrivals :
    iter 140 5683474 = 1 ∧ iter 113 51151265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5683474 ↔ P 51151265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5683474 ≠ iter k 51151265 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 616: u = 19 + 616*32 = 19731, B = 11365138, arrivals 71/155. -/
theorem cell4_arrivals :
    iter 71 11365138 = 1 ∧ iter 155 102286241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11365138 ↔ P 102286241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 11365138 = iter 154 102286241 := by
  decide +kernel
/-- Cell 5 at j = 616: u = 3 + 616*64 = 39427, B = 22710034, arrivals 156/107. -/
theorem cell5_arrivals :
    iter 156 22710034 = 1 ∧ iter 107 204390305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22710034 ↔ P 204390305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 22710034 ≠ iter k 204390305 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 616: u = 99 + 616*128 = 78947, B = 45473554, arrivals 97/143. -/
theorem cell6_arrivals :
    iter 97 45473554 = 1 ∧ iter 143 409261985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45473554 ↔ P 409261985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 45473554 = iter 142 409261985 := by
  decide +kernel
/-- Cell 7 at j = 616: u = 35 + 616*256 = 157731, B = 90853138, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 90853138 = 1 ∧ iter 136 817678241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90853138 ↔ P 817678241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9095573. -/
theorem cell7_meet : iter 16 90853138 = iter 16 817678241 := by
  decide +kernel
/-- Cell 8 at j = 616: u = 419 + 616*512 = 315811, B = 181907218, arrivals 75/75. -/
theorem cell8_arrivals :
    iter 75 181907218 = 1 ∧ iter 75 1637164961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181907218 ↔ P 1637164961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 13658447. -/
theorem cell8_meet : iter 18 181907218 = iter 18 1637164961 := by
  decide +kernel
/-- Cell 9 at j = 616: u = 675 + 616*1024 = 631459, B = 363720466, arrivals 119/119. -/
theorem cell9_arrivals :
    iter 119 363720466 = 1 ∧ iter 119 3273484193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363720466 ↔ P 3273484193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 3645425. -/
theorem cell9_meet : iter 32 363720466 = iter 32 3273484193 := by
  decide +kernel
/-- Cell 10 at j = 616: u = 163 + 616*2048 = 1261731, B = 726757138, arrivals 139/166. -/
theorem cell10_arrivals :
    iter 139 726757138 = 1 ∧ iter 166 6540814241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726757138 ↔ P 6540814241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 726757138 ≠ iter k 6540814241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 616: u = 1187 + 616*4096 = 2524323, B = 1454010130, arrivals 94/94. -/
theorem cell11_arrivals :
    iter 94 1454010130 = 1 ∧ iter 94 13086091169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1454010130 ↔ P 13086091169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 59, value 19235. -/
theorem cell11_meet : iter 59 1454010130 = iter 59 13086091169 := by
  decide +kernel
/-- Cell 12 at j = 616: u = 7331 + 616*8192 = 5053603, B = 2910875410, arrivals 111/168. -/
theorem cell12_arrivals :
    iter 111 2910875410 = 1 ∧ iter 168 26197878689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2910875410 ↔ P 26197878689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2910875410 ≠ iter k 26197878689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 616: u = 3235 + 616*16384 = 10095779, B = 5815168786, arrivals 169/188. -/
theorem cell13_arrivals :
    iter 169 5815168786 = 1 ∧ iter 188 52336519073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5815168786 ↔ P 52336519073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5815168786 ≠ iter k 52336519073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 616: u = 11427 + 616*32768 = 20196515, B = 11633192722, arrivals 105/105. -/
theorem cell14_arrivals :
    iter 105 11633192722 = 1 ∧ iter 105 104698734497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11633192722 ↔ P 104698734497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 864641. -/
theorem cell14_meet : iter 47 11633192722 = iter 47 104698734497 := by
  decide +kernel
/-- Cell 16 at j = 616: u = 27811 + 616*131072 = 80768163, B = 46522461970, arrivals 167/167. -/
theorem cell16_arrivals :
    iter 167 46522461970 = 1 ∧ iter 167 418702157729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46522461970 ↔ P 418702157729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 134, value 5348. -/
theorem cell16_meet : iter 134 46522461970 = iter 134 418702157729 := by
  decide +kernel
/-- Cell 17 at j = 616: u = 224419 + 616*262144 = 161705123, B = 93142150930, arrivals 184/230. -/
theorem cell17_arrivals :
    iter 184 93142150930 = 1 ∧ iter 230 838279358369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93142150930 ↔ P 838279358369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 229, value 2. -/
theorem cell17_meet : iter 229 93142150930 = iter 229 838279358369 := by
  decide +kernel
/-- Cell 18 at j = 616: u = 93347 + 616*524288 = 323054755, B = 186079538962, arrivals 166/169. -/
theorem cell18_arrivals :
    iter 166 186079538962 = 1 ∧ iter 169 1674715850657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186079538962 ↔ P 1674715850657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 186079538962 ≠ iter k 1674715850657 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 616: u = 409824419 + 616*452984832 = 279448480931, B = 160962325016338, arrivals 301/190. -/
theorem cell28_arrivals :
    iter 301 160962325016338 = 1 ∧ iter 190 1448660925147041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160962325016338 ↔ P 1448660925147041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 160962325016338 ≠ iter k 1448660925147041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 616: [3, 5, 10, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5683474 ≠ iter k 51151265 ∧
    iter k 22710034 ≠ iter k 204390305 ∧
    iter k 726757138 ≠ iter k 6540814241 ∧
    iter k 2910875410 ≠ iter k 26197878689 ∧
    iter k 5815168786 ≠ iter k 52336519073 ∧
    iter k 186079538962 ≠ iter k 1674715850657 ∧
    iter k 160962325016338 ≠ iter k 1448660925147041 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ616

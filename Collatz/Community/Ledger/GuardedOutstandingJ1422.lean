set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1422.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1422, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1422 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1422.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1422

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










/-- Cell 0 at j = 1422: u = 0 + 1422*2 = 2844, B = 1638226, arrivals 181/127. -/
theorem cell0_arrivals :
    iter 181 1638226 = 1 ∧ iter 127 14744033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1638226 ↔ P 14744033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 180, value 2. -/
theorem cell0_meet : iter 180 1638226 = iter 180 14744033 := by
  decide +kernel
/-- Cell 1 at j = 1422: u = 1 + 1422*4 = 5689, B = 3276946, arrivals 98/136. -/
theorem cell1_arrivals :
    iter 98 3276946 = 1 ∧ iter 136 29492513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3276946 ↔ P 29492513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 3276946 = iter 135 29492513 := by
  decide +kernel
/-- Cell 2 at j = 1422: u = 7 + 1422*8 = 11383, B = 6556690, arrivals 99/137. -/
theorem cell2_arrivals :
    iter 99 6556690 = 1 ∧ iter 137 59010209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6556690 ↔ P 59010209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 6556690 = iter 136 59010209 := by
  decide +kernel
/-- Cell 3 at j = 1422: u = 11 + 1422*16 = 22763, B = 13111570, arrivals 100/100. -/
theorem cell3_arrivals :
    iter 100 13111570 = 1 ∧ iter 100 118004129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13111570 ↔ P 118004129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 69, value 371. -/
theorem cell3_meet : iter 69 13111570 = iter 69 118004129 := by
  decide +kernel
/-- Cell 4 at j = 1422: u = 19 + 1422*32 = 45523, B = 26221330, arrivals 147/101. -/
theorem cell4_arrivals :
    iter 147 26221330 = 1 ∧ iter 101 235991969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26221330 ↔ P 235991969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 26221330 = iter 146 235991969 := by
  decide +kernel
/-- Cell 5 at j = 1422: u = 3 + 1422*64 = 91011, B = 52422418, arrivals 102/132. -/
theorem cell5_arrivals :
    iter 102 52422418 = 1 ∧ iter 132 471801761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52422418 ↔ P 471801761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 52422418 = iter 131 471801761 := by
  decide +kernel
/-- Cell 6 at j = 1422: u = 99 + 1422*128 = 182115, B = 104898322, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 104898322 = 1 ∧ iter 103 944084897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104898322 ↔ P 944084897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 76, value 209. -/
theorem cell6_meet : iter 76 104898322 = iter 76 944084897 := by
  decide +kernel
/-- Cell 7 at j = 1422: u = 35 + 1422*256 = 364067, B = 209702674, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 209702674 = 1 ∧ iter 134 1887324065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209702674 ↔ P 1887324065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 71, value 13331. -/
theorem cell7_meet : iter 71 209702674 = iter 71 1887324065 := by
  decide +kernel
/-- Cell 8 at j = 1422: u = 419 + 1422*512 = 728483, B = 419606290, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 419606290 = 1 ∧ iter 105 3776456609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419606290 ↔ P 3776456609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 47259011. -/
theorem cell8_meet : iter 19 419606290 = iter 19 3776456609 := by
  decide +kernel
/-- Cell 9 at j = 1422: u = 675 + 1422*1024 = 1456803, B = 839118610, arrivals 106/120. -/
theorem cell9_arrivals :
    iter 106 839118610 = 1 ∧ iter 120 7552067489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839118610 ↔ P 7552067489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 119, value 2. -/
theorem cell9_meet : iter 119 839118610 = iter 119 7552067489 := by
  decide +kernel
/-- Cell 10 at j = 1422: u = 163 + 1422*2048 = 2912419, B = 1677553426, arrivals 137/210. -/
theorem cell10_arrivals :
    iter 137 1677553426 = 1 ∧ iter 210 15097980833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1677553426 ↔ P 15097980833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1677553426 ≠ iter k 15097980833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1422: u = 1187 + 1422*4096 = 5825699, B = 3355602706, arrivals 203/108. -/
theorem cell11_arrivals :
    iter 203 3355602706 = 1 ∧ iter 108 30200424353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3355602706 ↔ P 30200424353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3355602706 ≠ iter k 30200424353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1422: u = 7331 + 1422*8192 = 11656355, B = 6714060562, arrivals 109/212. -/
theorem cell12_arrivals :
    iter 109 6714060562 = 1 ∧ iter 212 60426545057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6714060562 ↔ P 60426545057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6714060562 ≠ iter k 60426545057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1422: u = 3235 + 1422*16384 = 23301283, B = 13421539090, arrivals 124/224. -/
theorem cell13_arrivals :
    iter 124 13421539090 = 1 ∧ iter 224 120793851809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13421539090 ↔ P 120793851809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 13421539090 = iter 223 120793851809 := by
  decide +kernel
/-- Cell 14 at j = 1422: u = 11427 + 1422*32768 = 46607523, B = 26845933330, arrivals 125/157. -/
theorem cell14_arrivals :
    iter 125 26845933330 = 1 ∧ iter 157 241613399969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26845933330 ↔ P 241613399969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 156, value 2. -/
theorem cell14_meet : iter 156 26845933330 = iter 156 241613399969 := by
  decide +kernel
/-- Cell 16 at j = 1422: u = 27811 + 1422*131072 = 186412195, B = 107373424402, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 107373424402 = 1 ∧ iter 143 966360819617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107373424402 ↔ P 966360819617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 255377915. -/
theorem cell16_meet : iter 42 107373424402 = iter 42 966360819617 := by
  decide +kernel
/-- Cell 17 at j = 1422: u = 224419 + 1422*262144 = 372993187, B = 214844075794, arrivals 144/171. -/
theorem cell17_arrivals :
    iter 144 214844075794 = 1 ∧ iter 171 1933596682145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214844075794 ↔ P 1933596682145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 214844075794 ≠ iter k 1933596682145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1422: u = 93347 + 1422*524288 = 745630883, B = 429483388690, arrivals 107/237. -/
theorem cell18_arrivals :
    iter 107 429483388690 = 1 ∧ iter 237 3865350498209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429483388690 ↔ P 3865350498209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 236, value 2. -/
theorem cell18_meet : iter 236 429483388690 = iter 236 3865350498209 := by
  decide +kernel
/-- Cell 28 at j = 1422: u = 409824419 + 1422*452984832 = 644554255523, B = 371263251181330, arrivals 234/177. -/
theorem cell28_arrivals :
    iter 234 371263251181330 = 1 ∧ iter 177 3341369260631969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371263251181330 ↔ P 3341369260631969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 371263251181330 ≠ iter k 3341369260631969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1422: [10, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1677553426 ≠ iter k 15097980833 ∧
    iter k 3355602706 ≠ iter k 30200424353 ∧
    iter k 6714060562 ≠ iter k 60426545057 ∧
    iter k 214844075794 ≠ iter k 1933596682145 ∧
    iter k 371263251181330 ≠ iter k 3341369260631969 :=
  ⟨cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1422

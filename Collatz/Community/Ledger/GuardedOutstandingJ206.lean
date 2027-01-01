set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 206.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 206, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 206 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 206.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ206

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










/-- Cell 0 at j = 206: u = 0 + 206*2 = 412, B = 237394, arrivals 194/102. -/
theorem cell0_arrivals :
    iter 194 237394 = 1 ∧ iter 102 2136545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237394 ↔ P 2136545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 193, value 2. -/
theorem cell0_meet : iter 193 237394 = iter 193 2136545 := by
  decide +kernel
/-- Cell 1 at j = 206: u = 1 + 206*4 = 825, B = 475282, arrivals 157/100. -/
theorem cell1_arrivals :
    iter 157 475282 = 1 ∧ iter 100 4277537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475282 ↔ P 4277537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 475282 ≠ iter k 4277537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 206: u = 7 + 206*8 = 1655, B = 953362, arrivals 101/93. -/
theorem cell2_arrivals :
    iter 101 953362 = 1 ∧ iter 93 8580257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953362 ↔ P 8580257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 100, value 2. -/
theorem cell2_meet : iter 100 953362 = iter 100 8580257 := by
  decide +kernel
/-- Cell 3 at j = 206: u = 11 + 206*16 = 3307, B = 1904914, arrivals 102/262. -/
theorem cell3_arrivals :
    iter 102 1904914 = 1 ∧ iter 262 17144225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1904914 ↔ P 17144225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 261, value 2. -/
theorem cell3_meet : iter 261 1904914 = iter 261 17144225 := by
  decide +kernel
/-- Cell 4 at j = 206: u = 19 + 206*32 = 6611, B = 3808018, arrivals 103/95. -/
theorem cell4_arrivals :
    iter 103 3808018 = 1 ∧ iter 95 34272161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3808018 ↔ P 34272161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 102, value 2. -/
theorem cell4_meet : iter 102 3808018 = iter 102 34272161 := by
  decide +kernel
/-- Cell 5 at j = 206: u = 3 + 206*64 = 13187, B = 7595794, arrivals 123/134. -/
theorem cell5_arrivals :
    iter 123 7595794 = 1 ∧ iter 134 68362145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7595794 ↔ P 68362145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 7595794 ≠ iter k 68362145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 206: u = 99 + 206*128 = 26467, B = 15245074, arrivals 78/170. -/
theorem cell6_arrivals :
    iter 78 15245074 = 1 ∧ iter 170 137205665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15245074 ↔ P 137205665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 169, value 2. -/
theorem cell6_meet : iter 169 15245074 = iter 169 137205665 := by
  decide +kernel
/-- Cell 7 at j = 206: u = 35 + 206*256 = 52771, B = 30396178, arrivals 106/63. -/
theorem cell7_arrivals :
    iter 106 30396178 = 1 ∧ iter 63 273565601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30396178 ↔ P 273565601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 30396178 ≠ iter k 273565601 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 206: u = 419 + 206*512 = 105891, B = 60993298, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 60993298 = 1 ∧ iter 107 548939681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60993298 ↔ P 548939681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 6869495. -/
theorem cell8_meet : iter 19 60993298 = iter 19 548939681 := by
  decide +kernel
/-- Cell 9 at j = 206: u = 675 + 206*1024 = 211619, B = 121892626, arrivals 76/176. -/
theorem cell9_arrivals :
    iter 76 121892626 = 1 ∧ iter 176 1097033633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121892626 ↔ P 1097033633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 175, value 2. -/
theorem cell9_meet : iter 175 121892626 = iter 175 1097033633 := by
  decide +kernel
/-- Cell 10 at j = 206: u = 163 + 206*2048 = 422051, B = 243101458, arrivals 93/131. -/
theorem cell10_arrivals :
    iter 93 243101458 = 1 ∧ iter 131 2187913121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243101458 ↔ P 2187913121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 130, value 2. -/
theorem cell10_meet : iter 130 243101458 = iter 130 2187913121 := by
  decide +kernel
/-- Cell 11 at j = 206: u = 1187 + 206*4096 = 844963, B = 486698770, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 486698770 = 1 ∧ iter 167 4380288929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486698770 ↔ P 4380288929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 6113. -/
theorem cell11_meet : iter 67 486698770 = iter 67 4380288929 := by
  decide +kernel
/-- Cell 12 at j = 206: u = 7331 + 206*8192 = 1694883, B = 976252690, arrivals 111/103. -/
theorem cell12_arrivals :
    iter 111 976252690 = 1 ∧ iter 103 8786274209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976252690 ↔ P 8786274209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 110, value 2. -/
theorem cell12_meet : iter 110 976252690 = iter 110 8786274209 := by
  decide +kernel
/-- Cell 13 at j = 206: u = 3235 + 206*16384 = 3378339, B = 1945923346, arrivals 169/207. -/
theorem cell13_arrivals :
    iter 169 1945923346 = 1 ∧ iter 207 17513310113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1945923346 ↔ P 17513310113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 1945923346 = iter 206 17513310113 := by
  decide +kernel
/-- Cell 14 at j = 206: u = 11427 + 206*32768 = 6761635, B = 3894701842, arrivals 132/151. -/
theorem cell14_arrivals :
    iter 132 3894701842 = 1 ∧ iter 151 35052316577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3894701842 ↔ P 35052316577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3894701842 ≠ iter k 35052316577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 206: u = 27811 + 206*131072 = 27028643, B = 15568498450, arrivals 164/294. -/
theorem cell16_arrivals :
    iter 164 15568498450 = 1 ∧ iter 294 140116486049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15568498450 ↔ P 140116486049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 293, value 2. -/
theorem cell16_meet : iter 293 15568498450 = iter 293 140116486049 := by
  decide +kernel
/-- Cell 17 at j = 206: u = 224419 + 206*262144 = 54226083, B = 31234223890, arrivals 116/230. -/
theorem cell17_arrivals :
    iter 116 31234223890 = 1 ∧ iter 230 281108015009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31234223890 ↔ P 281108015009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 229, value 2. -/
theorem cell17_meet : iter 229 31234223890 = iter 229 281108015009 := by
  decide +kernel
/-- Cell 18 at j = 206: u = 93347 + 206*524288 = 108096675, B = 62263684882, arrivals 201/139. -/
theorem cell18_arrivals :
    iter 201 62263684882 = 1 ∧ iter 139 560373163937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62263684882 ↔ P 560373163937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 62263684882 = iter 200 560373163937 := by
  decide +kernel
/-- Cell 28 at j = 206: u = 409824419 + 206*452984832 = 93724699811, B = 53985427091218, arrivals 271/282. -/
theorem cell28_arrivals :
    iter 271 53985427091218 = 1 ∧ iter 282 485868843820961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53985427091218 ↔ P 485868843820961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 53985427091218 ≠ iter k 485868843820961 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 206: [1, 5, 7, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 475282 ≠ iter k 4277537 ∧
    iter k 7595794 ≠ iter k 68362145 ∧
    iter k 30396178 ≠ iter k 273565601 ∧
    iter k 3894701842 ≠ iter k 35052316577 ∧
    iter k 53985427091218 ≠ iter k 485868843820961 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ206

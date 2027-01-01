set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1273.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1273, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1273 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1273.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1273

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










/-- Cell 0 at j = 1273: u = 0 + 1273*2 = 2546, B = 1466578, arrivals 119/130. -/
theorem cell0_arrivals :
    iter 119 1466578 = 1 ∧ iter 130 13199201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1466578 ↔ P 13199201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1466578 ≠ iter k 13199201 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1273: u = 1 + 1273*4 = 5093, B = 2933650, arrivals 120/166. -/
theorem cell1_arrivals :
    iter 120 2933650 = 1 ∧ iter 166 26402849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2933650 ↔ P 26402849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 2933650 = iter 165 26402849 := by
  decide +kernel
/-- Cell 2 at j = 1273: u = 7 + 1273*8 = 10191, B = 5870098, arrivals 132/159. -/
theorem cell2_arrivals :
    iter 132 5870098 = 1 ∧ iter 159 52830881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5870098 ↔ P 52830881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5870098 ≠ iter k 52830881 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1273: u = 11 + 1273*16 = 20379, B = 11738386, arrivals 103/141. -/
theorem cell3_arrivals :
    iter 103 11738386 = 1 ∧ iter 141 105645473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11738386 ↔ P 105645473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 11738386 = iter 140 105645473 := by
  decide +kernel
/-- Cell 4 at j = 1273: u = 19 + 1273*32 = 40755, B = 23474962, arrivals 104/88. -/
theorem cell4_arrivals :
    iter 104 23474962 = 1 ∧ iter 88 211274657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23474962 ↔ P 211274657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 103, value 2. -/
theorem cell4_meet : iter 103 23474962 = iter 103 211274657 := by
  decide +kernel
/-- Cell 5 at j = 1273: u = 3 + 1273*64 = 81475, B = 46929682, arrivals 208/132. -/
theorem cell5_arrivals :
    iter 208 46929682 = 1 ∧ iter 132 422367137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46929682 ↔ P 422367137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 207, value 2. -/
theorem cell5_meet : iter 207 46929682 = iter 207 422367137 := by
  decide +kernel
/-- Cell 6 at j = 1273: u = 99 + 1273*128 = 163043, B = 93912850, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 93912850 = 1 ∧ iter 117 845215649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93912850 ↔ P 845215649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 10577126. -/
theorem cell6_meet : iter 19 93912850 = iter 19 845215649 := by
  decide +kernel
/-- Cell 7 at j = 1273: u = 35 + 1273*256 = 325923, B = 187731730, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 187731730 = 1 ∧ iter 134 1689585569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187731730 ↔ P 1689585569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 28191557. -/
theorem cell7_meet : iter 17 187731730 = iter 17 1689585569 := by
  decide +kernel
/-- Cell 8 at j = 1273: u = 419 + 1273*512 = 652195, B = 375664402, arrivals 211/127. -/
theorem cell8_arrivals :
    iter 211 375664402 = 1 ∧ iter 127 3380979617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375664402 ↔ P 3380979617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 210, value 2. -/
theorem cell8_meet : iter 210 375664402 = iter 210 3380979617 := by
  decide +kernel
/-- Cell 9 at j = 1273: u = 675 + 1273*1024 = 1304227, B = 751234834, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 751234834 = 1 ∧ iter 166 6761113505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751234834 ↔ P 6761113505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 15058649. -/
theorem cell9_meet : iter 31 751234834 = iter 31 6761113505 := by
  decide +kernel
/-- Cell 10 at j = 1273: u = 163 + 1273*2048 = 2607267, B = 1501785874, arrivals 140/140. -/
theorem cell10_arrivals :
    iter 140 1501785874 = 1 ∧ iter 140 13516072865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1501785874 ↔ P 13516072865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 111, value 911. -/
theorem cell10_meet : iter 111 1501785874 = iter 111 13516072865 := by
  decide +kernel
/-- Cell 11 at j = 1273: u = 1187 + 1273*4096 = 5215395, B = 3004067602, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 3004067602 = 1 ∧ iter 141 27036608417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3004067602 ↔ P 27036608417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 47578952. -/
theorem cell11_meet : iter 25 3004067602 = iter 25 27036608417 := by
  decide +kernel
/-- Cell 12 at j = 1273: u = 7331 + 1273*8192 = 10435747, B = 6010990354, arrivals 169/215. -/
theorem cell12_arrivals :
    iter 169 6010990354 = 1 ∧ iter 215 54098913185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6010990354 ↔ P 54098913185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 6010990354 = iter 214 54098913185 := by
  decide +kernel
/-- Cell 13 at j = 1273: u = 3235 + 1273*16384 = 20860067, B = 12015398674, arrivals 170/159. -/
theorem cell13_arrivals :
    iter 170 12015398674 = 1 ∧ iter 159 108138588065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12015398674 ↔ P 108138588065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12015398674 ≠ iter k 108138588065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1273: u = 11427 + 1273*32768 = 41725091, B = 24033652498, arrivals 160/198. -/
theorem cell14_arrivals :
    iter 160 24033652498 = 1 ∧ iter 198 216302872481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24033652498 ↔ P 216302872481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 24033652498 = iter 197 216302872481 := by
  decide +kernel
/-- Cell 16 at j = 1273: u = 27811 + 1273*131072 = 166882467, B = 96124301074, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 96124301074 = 1 ∧ iter 146 865118709665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96124301074 ↔ P 865118709665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 61, value 317891. -/
theorem cell16_meet : iter 61 96124301074 = iter 61 865118709665 := by
  decide +kernel
/-- Cell 17 at j = 1273: u = 224419 + 1273*262144 = 333933731, B = 192345829138, arrivals 266/220. -/
theorem cell17_arrivals :
    iter 266 192345829138 = 1 ∧ iter 220 1731112462241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192345829138 ↔ P 1731112462241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 192345829138 = iter 265 1731112462241 := by
  decide +kernel
/-- Cell 18 at j = 1273: u = 93347 + 1273*524288 = 667511971, B = 384486895378, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 384486895378 = 1 ∧ iter 148 3460382058401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384486895378 ↔ P 3460382058401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 88, value 135938. -/
theorem cell18_meet : iter 88 384486895378 = iter 88 3460382058401 := by
  decide +kernel
/-- Cell 28 at j = 1273: u = 409824419 + 1273*452984832 = 577059515555, B = 332386280959762, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 332386280959762 = 1 ∧ iter 161 2991476528637857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332386280959762 ↔ P 2991476528637857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 2058725279. -/
theorem cell28_meet : iter 49 332386280959762 = iter 49 2991476528637857 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1273: [0, 2, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1466578 ≠ iter k 13199201 ∧
    iter k 5870098 ≠ iter k 52830881 ∧
    iter k 12015398674 ≠ iter k 108138588065 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1273

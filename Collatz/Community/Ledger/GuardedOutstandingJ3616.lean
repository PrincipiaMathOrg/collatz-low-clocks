set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3616.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3616, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3616 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3616.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3616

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










/-- Cell 0 at j = 3616: u = 0 + 3616*2 = 7232, B = 4165714, arrivals 214/106. -/
theorem cell0_arrivals :
    iter 214 4165714 = 1 ∧ iter 106 37491425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4165714 ↔ P 37491425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 213, value 2. -/
theorem cell0_meet : iter 213 4165714 = iter 213 37491425 := by
  decide +kernel
/-- Cell 1 at j = 3616: u = 1 + 3616*4 = 14465, B = 8331922, arrivals 58/139. -/
theorem cell1_arrivals :
    iter 58 8331922 = 1 ∧ iter 139 74987297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8331922 ↔ P 74987297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8331922 ≠ iter k 74987297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3616: u = 7 + 3616*8 = 28935, B = 16666642, arrivals 140/94. -/
theorem cell2_arrivals :
    iter 140 16666642 = 1 ∧ iter 94 149999777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16666642 ↔ P 149999777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 16666642 = iter 139 149999777 := by
  decide +kernel
/-- Cell 3 at j = 3616: u = 11 + 3616*16 = 57867, B = 33331474, arrivals 125/179. -/
theorem cell3_arrivals :
    iter 125 33331474 = 1 ∧ iter 179 299983265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33331474 ↔ P 299983265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 33331474 = iter 178 299983265 := by
  decide +kernel
/-- Cell 4 at j = 3616: u = 19 + 3616*32 = 115731, B = 66661138, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 66661138 = 1 ∧ iter 126 599950241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66661138 ↔ P 599950241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 97, value 911. -/
theorem cell4_meet : iter 97 66661138 = iter 97 599950241 := by
  decide +kernel
/-- Cell 5 at j = 3616: u = 3 + 3616*64 = 231427, B = 133302034, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 133302034 = 1 ∧ iter 97 1199718305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133302034 ↔ P 1199718305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 33780179. -/
theorem cell5_meet : iter 21 133302034 = iter 21 1199718305 := by
  decide +kernel
/-- Cell 6 at j = 3616: u = 99 + 3616*128 = 462947, B = 266657554, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 266657554 = 1 ∧ iter 98 2399917985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266657554 ↔ P 2399917985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 4751291. -/
theorem cell6_meet : iter 28 266657554 = iter 28 2399917985 := by
  decide +kernel
/-- Cell 7 at j = 3616: u = 35 + 3616*256 = 925731, B = 533221138, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 533221138 = 1 ∧ iter 137 4798990241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533221138 ↔ P 4798990241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53382323. -/
theorem cell7_meet : iter 16 533221138 = iter 16 4798990241 := by
  decide +kernel
/-- Cell 8 at j = 3616: u = 419 + 3616*512 = 1851811, B = 1066643218, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 1066643218 = 1 ∧ iter 130 9599788961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066643218 ↔ P 9599788961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 80088572. -/
theorem cell8_meet : iter 18 1066643218 = iter 18 9599788961 := by
  decide +kernel
/-- Cell 9 at j = 3616: u = 675 + 3616*1024 = 3703459, B = 2133192466, arrivals 131/215. -/
theorem cell9_arrivals :
    iter 131 2133192466 = 1 ∧ iter 215 19198732193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2133192466 ↔ P 19198732193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 214, value 2. -/
theorem cell9_meet : iter 214 2133192466 = iter 214 19198732193 := by
  decide +kernel
/-- Cell 10 at j = 3616: u = 163 + 3616*2048 = 7405731, B = 4265701138, arrivals 148/116. -/
theorem cell10_arrivals :
    iter 148 4265701138 = 1 ∧ iter 116 38391310241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4265701138 ↔ P 38391310241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4265701138 = iter 147 38391310241 := by
  decide +kernel
/-- Cell 11 at j = 3616: u = 1187 + 3616*4096 = 14812323, B = 8531898130, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 8531898130 = 1 ∧ iter 117 76787083169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8531898130 ↔ P 76787083169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 4815470. -/
theorem cell11_meet : iter 52 8531898130 = iter 52 76787083169 := by
  decide +kernel
/-- Cell 12 at j = 3616: u = 7331 + 3616*8192 = 29629603, B = 17066651410, arrivals 104/104. -/
theorem cell12_arrivals :
    iter 104 17066651410 = 1 ∧ iter 104 153599862689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17066651410 ↔ P 153599862689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 80, value 236. -/
theorem cell12_meet : iter 80 17066651410 = iter 80 153599862689 := by
  decide +kernel
/-- Cell 13 at j = 3616: u = 3235 + 3616*16384 = 59247779, B = 34126720786, arrivals 151/292. -/
theorem cell13_arrivals :
    iter 151 34126720786 = 1 ∧ iter 292 307140487073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34126720786 ↔ P 307140487073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34126720786 ≠ iter k 307140487073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3616: u = 11427 + 3616*32768 = 118500515, B = 68256296722, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 68256296722 = 1 ∧ iter 190 614306670497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68256296722 ↔ P 614306670497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 19524989. -/
theorem cell14_meet : iter 72 68256296722 = iter 72 614306670497 := by
  decide +kernel
/-- Cell 16 at j = 3616: u = 27811 + 3616*131072 = 473984163, B = 273014877970, arrivals 154/192. -/
theorem cell16_arrivals :
    iter 154 273014877970 = 1 ∧ iter 192 2457133901729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273014877970 ↔ P 2457133901729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 273014877970 = iter 191 2457133901729 := by
  decide +kernel
/-- Cell 17 at j = 3616: u = 224419 + 3616*262144 = 948137123, B = 546126982930, arrivals 139/277. -/
theorem cell17_arrivals :
    iter 139 546126982930 = 1 ∧ iter 277 4915142846369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546126982930 ↔ P 4915142846369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 276, value 2. -/
theorem cell17_meet : iter 276 546126982930 = iter 276 4915142846369 := by
  decide +kernel
/-- Cell 18 at j = 3616: u = 93347 + 3616*524288 = 1895918755, B = 1092049202962, arrivals 124/124. -/
theorem cell18_arrivals :
    iter 124 1092049202962 = 1 ∧ iter 124 9828442826657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092049202962 ↔ P 9828442826657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 41, value 577186580. -/
theorem cell18_meet : iter 41 1092049202962 = iter 41 9828442826657 := by
  decide +kernel
/-- Cell 28 at j = 3616: u = 409824419 + 3616*452984832 = 1638402976931, B = 943720114712338, arrivals 134/199. -/
theorem cell28_arrivals :
    iter 134 943720114712338 = 1 ∧ iter 199 8493481032411041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943720114712338 ↔ P 8493481032411041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 943720114712338 ≠ iter k 8493481032411041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 3616: [1, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8331922 ≠ iter k 74987297 ∧
    iter k 34126720786 ≠ iter k 307140487073 ∧
    iter k 943720114712338 ≠ iter k 8493481032411041 :=
  ⟨cell1_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3616

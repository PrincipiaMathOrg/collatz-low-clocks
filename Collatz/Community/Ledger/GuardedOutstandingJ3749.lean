set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3749.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3749, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3749 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3749.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3749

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










/-- Cell 0 at j = 3749: u = 0 + 3749*2 = 7498, B = 4318930, arrivals 176/73. -/
theorem cell0_arrivals :
    iter 176 4318930 = 1 ∧ iter 73 38870369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4318930 ↔ P 38870369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4318930 ≠ iter k 38870369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3749: u = 1 + 3749*4 = 14997, B = 8638354, arrivals 74/131. -/
theorem cell1_arrivals :
    iter 74 8638354 = 1 ∧ iter 131 77745185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8638354 ↔ P 77745185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8638354 ≠ iter k 77745185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3749: u = 7 + 3749*8 = 29999, B = 17279506, arrivals 83/224. -/
theorem cell2_arrivals :
    iter 83 17279506 = 1 ∧ iter 224 155515553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17279506 ↔ P 155515553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17279506 ≠ iter k 155515553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3749: u = 11 + 3749*16 = 59995, B = 34557202, arrivals 84/133. -/
theorem cell3_arrivals :
    iter 84 34557202 = 1 ∧ iter 133 311014817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34557202 ↔ P 311014817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34557202 ≠ iter k 311014817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3749: u = 19 + 3749*32 = 119987, B = 69112594, arrivals 161/253. -/
theorem cell4_arrivals :
    iter 161 69112594 = 1 ∧ iter 253 622013345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69112594 ↔ P 622013345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 252, value 2. -/
theorem cell4_meet : iter 252 69112594 = iter 252 622013345 := by
  decide +kernel
/-- Cell 5 at j = 3749: u = 3 + 3749*64 = 239939, B = 138204946, arrivals 154/89. -/
theorem cell5_arrivals :
    iter 154 138204946 = 1 ∧ iter 89 1243844513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138204946 ↔ P 1243844513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138204946 ≠ iter k 1243844513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3749: u = 99 + 3749*128 = 479971, B = 276463378, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 276463378 = 1 ∧ iter 136 2488170401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276463378 ↔ P 2488170401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 35029406. -/
theorem cell6_meet : iter 22 276463378 = iter 22 2488170401 := by
  decide +kernel
/-- Cell 7 at j = 3749: u = 35 + 3749*256 = 959779, B = 552832786, arrivals 229/137. -/
theorem cell7_arrivals :
    iter 229 552832786 = 1 ∧ iter 137 4975495073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552832786 ↔ P 4975495073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 228, value 2. -/
theorem cell7_meet : iter 228 552832786 = iter 228 4975495073 := by
  decide +kernel
/-- Cell 8 at j = 3749: u = 419 + 3749*512 = 1919907, B = 1105866514, arrivals 165/138. -/
theorem cell8_arrivals :
    iter 165 1105866514 = 1 ∧ iter 138 9952798625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1105866514 ↔ P 9952798625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1105866514 ≠ iter k 9952798625 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3749: u = 675 + 3749*1024 = 3839651, B = 2211639058, arrivals 231/231. -/
theorem cell9_arrivals :
    iter 231 2211639058 = 1 ∧ iter 231 19904751521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2211639058 ↔ P 19904751521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 39406871. -/
theorem cell9_meet : iter 28 2211639058 = iter 28 19904751521 := by
  decide +kernel
/-- Cell 10 at j = 3749: u = 163 + 3749*2048 = 7678115, B = 4422594322, arrivals 186/186. -/
theorem cell10_arrivals :
    iter 186 4422594322 = 1 ∧ iter 186 39803348897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4422594322 ↔ P 39803348897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 101, value 1253. -/
theorem cell10_meet : iter 101 4422594322 = iter 101 39803348897 := by
  decide +kernel
/-- Cell 11 at j = 3749: u = 1187 + 3749*4096 = 15357091, B = 8845684498, arrivals 187/144. -/
theorem cell11_arrivals :
    iter 187 8845684498 = 1 ∧ iter 144 79611160481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8845684498 ↔ P 79611160481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8845684498 ≠ iter k 79611160481 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3749: u = 7331 + 3749*8192 = 30719139, B = 17694224146, arrivals 234/253. -/
theorem cell12_arrivals :
    iter 234 17694224146 = 1 ∧ iter 253 159248017313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17694224146 ↔ P 159248017313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17694224146 ≠ iter k 159248017313 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3749: u = 3235 + 3749*16384 = 61426851, B = 35381866258, arrivals 143/162. -/
theorem cell13_arrivals :
    iter 143 35381866258 = 1 ∧ iter 162 318436796321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35381866258 ↔ P 318436796321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35381866258 ≠ iter k 318436796321 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3749: u = 11427 + 3749*32768 = 122858659, B = 70766587666, arrivals 209/171. -/
theorem cell14_arrivals :
    iter 209 70766587666 = 1 ∧ iter 171 636899288993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70766587666 ↔ P 636899288993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 70766587666 = iter 208 636899288993 := by
  decide +kernel
/-- Cell 16 at j = 3749: u = 27811 + 3749*131072 = 491416739, B = 283056041746, arrivals 146/149. -/
theorem cell16_arrivals :
    iter 146 283056041746 = 1 ∧ iter 149 2547504375713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283056041746 ↔ P 2547504375713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 283056041746 ≠ iter k 2547504375713 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3749: u = 224419 + 3749*262144 = 983002275, B = 566209310482, arrivals 174/239. -/
theorem cell17_arrivals :
    iter 174 566209310482 = 1 ∧ iter 239 5095883794337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566209310482 ↔ P 5095883794337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 566209310482 ≠ iter k 5095883794337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3749: u = 93347 + 3749*524288 = 1965649059, B = 1132213858066, arrivals 175/259. -/
theorem cell18_arrivals :
    iter 175 1132213858066 = 1 ∧ iter 259 10189924722593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1132213858066 ↔ P 10189924722593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 1132213858066 = iter 258 10189924722593 := by
  decide +kernel
/-- Cell 28 at j = 3749: u = 409824419 + 3749*452984832 = 1698649959587, B = 978422376722194, arrivals 264/329. -/
theorem cell28_arrivals :
    iter 264 978422376722194 = 1 ∧ iter 329 8805801390499745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978422376722194 ↔ P 8805801390499745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 978422376722194 ≠ iter k 8805801390499745 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 3749: [0, 1, 2, 3, 5, 8, 11, 12, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4318930 ≠ iter k 38870369 ∧
    iter k 8638354 ≠ iter k 77745185 ∧
    iter k 17279506 ≠ iter k 155515553 ∧
    iter k 34557202 ≠ iter k 311014817 ∧
    iter k 138204946 ≠ iter k 1243844513 ∧
    iter k 1105866514 ≠ iter k 9952798625 ∧
    iter k 8845684498 ≠ iter k 79611160481 ∧
    iter k 17694224146 ≠ iter k 159248017313 ∧
    iter k 35381866258 ≠ iter k 318436796321 ∧
    iter k 283056041746 ≠ iter k 2547504375713 ∧
    iter k 566209310482 ≠ iter k 5095883794337 ∧
    iter k 978422376722194 ≠ iter k 8805801390499745 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3749

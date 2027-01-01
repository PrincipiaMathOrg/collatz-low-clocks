set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3293.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3293, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3293 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3293.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3293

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










/-- Cell 0 at j = 3293: u = 0 + 3293*2 = 6586, B = 3793618, arrivals 71/282. -/
theorem cell0_arrivals :
    iter 71 3793618 = 1 ∧ iter 282 34142561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3793618 ↔ P 34142561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3793618 ≠ iter k 34142561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3293: u = 1 + 3293*4 = 13173, B = 7587730, arrivals 123/104. -/
theorem cell1_arrivals :
    iter 123 7587730 = 1 ∧ iter 104 68289569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7587730 ↔ P 68289569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7587730 ≠ iter k 68289569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3293: u = 7 + 3293*8 = 26351, B = 15178258, arrivals 89/124. -/
theorem cell2_arrivals :
    iter 89 15178258 = 1 ∧ iter 124 136604321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15178258 ↔ P 136604321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15178258 ≠ iter k 136604321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3293: u = 11 + 3293*16 = 52699, B = 30354706, arrivals 136/136. -/
theorem cell3_arrivals :
    iter 136 30354706 = 1 ∧ iter 136 273192353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30354706 ↔ P 273192353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 61, value 2711. -/
theorem cell3_meet : iter 61 30354706 = iter 61 273192353 := by
  decide +kernel
/-- Cell 4 at j = 3293: u = 19 + 3293*32 = 105395, B = 60707602, arrivals 159/110. -/
theorem cell4_arrivals :
    iter 159 60707602 = 1 ∧ iter 110 546368417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60707602 ↔ P 546368417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60707602 ≠ iter k 546368417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3293: u = 3 + 3293*64 = 210755, B = 121394962, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 121394962 = 1 ∧ iter 111 1092554657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121394962 ↔ P 1092554657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 19467083. -/
theorem cell5_meet : iter 28 121394962 = iter 28 1092554657 := by
  decide +kernel
/-- Cell 6 at j = 3293: u = 99 + 3293*128 = 421603, B = 242843410, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 242843410 = 1 ∧ iter 177 2185590689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242843410 ↔ P 2185590689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 7301765. -/
theorem cell6_meet : iter 32 242843410 = iter 32 2185590689 := by
  decide +kernel
/-- Cell 7 at j = 3293: u = 35 + 3293*256 = 843043, B = 485592850, arrivals 186/113. -/
theorem cell7_arrivals :
    iter 186 485592850 = 1 ∧ iter 113 4370335649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485592850 ↔ P 4370335649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 485592850 ≠ iter k 4370335649 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3293: u = 419 + 3293*512 = 1686435, B = 971386642, arrivals 141/95. -/
theorem cell8_arrivals :
    iter 141 971386642 = 1 ∧ iter 95 8742479777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971386642 ↔ P 8742479777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 971386642 = iter 140 8742479777 := by
  decide +kernel
/-- Cell 9 at j = 3293: u = 675 + 3293*1024 = 3372707, B = 1942679314, arrivals 196/150. -/
theorem cell9_arrivals :
    iter 196 1942679314 = 1 ∧ iter 150 17484113825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1942679314 ↔ P 17484113825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 195, value 2. -/
theorem cell9_meet : iter 195 1942679314 = iter 195 17484113825 := by
  decide +kernel
/-- Cell 10 at j = 3293: u = 163 + 3293*2048 = 6744227, B = 3884674834, arrivals 132/254. -/
theorem cell10_arrivals :
    iter 132 3884674834 = 1 ∧ iter 254 34962073505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3884674834 ↔ P 34962073505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 253, value 2. -/
theorem cell10_meet : iter 253 3884674834 = iter 253 34962073505 := by
  decide +kernel
/-- Cell 11 at j = 3293: u = 1187 + 3293*4096 = 13489315, B = 7769845522, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 7769845522 = 1 ∧ iter 166 69928609697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7769845522 ↔ P 69928609697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 105, value 100244. -/
theorem cell11_meet : iter 105 7769845522 = iter 105 69928609697 := by
  decide +kernel
/-- Cell 12 at j = 3293: u = 7331 + 3293*8192 = 26983587, B = 15542546194, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 15542546194 = 1 ∧ iter 134 139882915745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15542546194 ↔ P 139882915745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 52, value 2924111. -/
theorem cell12_meet : iter 52 15542546194 = iter 52 139882915745 := by
  decide +kernel
/-- Cell 13 at j = 3293: u = 3235 + 3293*16384 = 53955747, B = 31078510354, arrivals 284/146. -/
theorem cell13_arrivals :
    iter 284 31078510354 = 1 ∧ iter 146 279706593185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31078510354 ↔ P 279706593185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 283, value 2. -/
theorem cell13_meet : iter 283 31078510354 = iter 283 279706593185 := by
  decide +kernel
/-- Cell 14 at j = 3293: u = 11427 + 3293*32768 = 107916451, B = 62159875858, arrivals 220/101. -/
theorem cell14_arrivals :
    iter 220 62159875858 = 1 ∧ iter 101 559438882721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62159875858 ↔ P 559438882721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62159875858 ≠ iter k 559438882721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3293: u = 27811 + 3293*131072 = 431647907, B = 248629194514, arrivals 149/160. -/
theorem cell16_arrivals :
    iter 149 248629194514 = 1 ∧ iter 160 2237662750625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248629194514 ↔ P 2237662750625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 248629194514 ≠ iter k 2237662750625 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3293: u = 224419 + 3293*262144 = 863464611, B = 497355616018, arrivals 150/307. -/
theorem cell17_arrivals :
    iter 150 497355616018 = 1 ∧ iter 307 4476200544161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497355616018 ↔ P 4476200544161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 497355616018 ≠ iter k 4476200544161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3293: u = 93347 + 3293*524288 = 1726573731, B = 994506469138, arrivals 105/224. -/
theorem cell18_arrivals :
    iter 105 994506469138 = 1 ∧ iter 224 8950558222241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994506469138 ↔ P 8950558222241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 994506469138 ≠ iter k 8950558222241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3293: u = 409824419 + 3293*452984832 = 1492088876195, B = 859443192688402, arrivals 110/267. -/
theorem cell28_arrivals :
    iter 110 859443192688402 = 1 ∧ iter 267 7734988734195617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859443192688402 ↔ P 7734988734195617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 859443192688402 ≠ iter k 7734988734195617 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3293: [0, 1, 2, 4, 7, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3793618 ≠ iter k 34142561 ∧
    iter k 7587730 ≠ iter k 68289569 ∧
    iter k 15178258 ≠ iter k 136604321 ∧
    iter k 60707602 ≠ iter k 546368417 ∧
    iter k 485592850 ≠ iter k 4370335649 ∧
    iter k 62159875858 ≠ iter k 559438882721 ∧
    iter k 248629194514 ≠ iter k 2237662750625 ∧
    iter k 497355616018 ≠ iter k 4476200544161 ∧
    iter k 994506469138 ≠ iter k 8950558222241 ∧
    iter k 859443192688402 ≠ iter k 7734988734195617 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3293

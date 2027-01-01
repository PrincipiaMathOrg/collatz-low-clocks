set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3352.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3352, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3352 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3352.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3352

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










/-- Cell 0 at j = 3352: u = 0 + 3352*2 = 6704, B = 3861586, arrivals 152/206. -/
theorem cell0_arrivals :
    iter 152 3861586 = 1 ∧ iter 206 34754273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3861586 ↔ P 34754273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 205, value 2. -/
theorem cell0_meet : iter 205 3861586 = iter 205 34754273 := by
  decide +kernel
/-- Cell 1 at j = 3352: u = 1 + 3352*4 = 13409, B = 7723666, arrivals 85/77. -/
theorem cell1_arrivals :
    iter 85 7723666 = 1 ∧ iter 77 69512993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7723666 ↔ P 69512993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 84, value 2. -/
theorem cell1_meet : iter 84 7723666 = iter 84 69512993 := by
  decide +kernel
/-- Cell 2 at j = 3352: u = 7 + 3352*8 = 26823, B = 15450130, arrivals 143/78. -/
theorem cell2_arrivals :
    iter 143 15450130 = 1 ∧ iter 78 139051169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15450130 ↔ P 139051169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15450130 ≠ iter k 139051169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3352: u = 11 + 3352*16 = 53643, B = 30898450, arrivals 152/139. -/
theorem cell3_arrivals :
    iter 152 30898450 = 1 ∧ iter 139 278086049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30898450 ↔ P 278086049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30898450 ≠ iter k 278086049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3352: u = 19 + 3352*32 = 107283, B = 61795090, arrivals 88/88. -/
theorem cell4_arrivals :
    iter 88 61795090 = 1 ∧ iter 88 556155809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61795090 ↔ P 556155809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 5219849. -/
theorem cell4_meet : iter 21 61795090 = iter 21 556155809 := by
  decide +kernel
/-- Cell 5 at j = 3352: u = 3 + 3352*64 = 214531, B = 123569938, arrivals 165/127. -/
theorem cell5_arrivals :
    iter 165 123569938 = 1 ∧ iter 127 1112129441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123569938 ↔ P 1112129441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 123569938 = iter 164 1112129441 := by
  decide +kernel
/-- Cell 6 at j = 3352: u = 99 + 3352*128 = 429155, B = 247193362, arrivals 166/128. -/
theorem cell6_arrivals :
    iter 166 247193362 = 1 ∧ iter 128 2224740257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247193362 ↔ P 2224740257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 247193362 = iter 165 2224740257 := by
  decide +kernel
/-- Cell 7 at j = 3352: u = 35 + 3352*256 = 858147, B = 494292754, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 494292754 = 1 ∧ iter 148 4448634785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494292754 ↔ P 4448634785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49485089. -/
theorem cell7_meet : iter 16 494292754 = iter 16 4448634785 := by
  decide +kernel
/-- Cell 8 at j = 3352: u = 419 + 3352*512 = 1716643, B = 988786450, arrivals 252/252. -/
theorem cell8_arrivals :
    iter 252 988786450 = 1 ∧ iter 252 8899078049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988786450 ↔ P 8899078049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 74242721. -/
theorem cell8_meet : iter 18 988786450 = iter 18 8899078049 := by
  decide +kernel
/-- Cell 9 at j = 3352: u = 675 + 3352*1024 = 3433123, B = 1977478930, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 1977478930 = 1 ∧ iter 145 17797310369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1977478930 ↔ P 17797310369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 31319660. -/
theorem cell9_meet : iter 25 1977478930 = iter 25 17797310369 := by
  decide +kernel
/-- Cell 10 at j = 3352: u = 163 + 3352*2048 = 6865059, B = 3954274066, arrivals 94/162. -/
theorem cell10_arrivals :
    iter 94 3954274066 = 1 ∧ iter 162 35588466593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3954274066 ↔ P 35588466593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3954274066 = iter 161 35588466593 := by
  decide +kernel
/-- Cell 11 at j = 3352: u = 1187 + 3352*4096 = 13730979, B = 7909043986, arrivals 87/236. -/
theorem cell11_arrivals :
    iter 87 7909043986 = 1 ∧ iter 236 71181395873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7909043986 ↔ P 71181395873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7909043986 ≠ iter k 71181395873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3352: u = 7331 + 3352*8192 = 27466915, B = 15820943122, arrivals 145/161. -/
theorem cell12_arrivals :
    iter 145 15820943122 = 1 ∧ iter 161 142388488097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15820943122 ↔ P 142388488097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 15820943122 = iter 160 142388488097 := by
  decide +kernel
/-- Cell 13 at j = 3352: u = 3235 + 3352*16384 = 54922403, B = 31635304210, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 31635304210 = 1 ∧ iter 135 284717737889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31635304210 ↔ P 284717737889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 99, value 443. -/
theorem cell13_meet : iter 99 31635304210 = iter 99 284717737889 := by
  decide +kernel
/-- Cell 14 at j = 3352: u = 11427 + 3352*32768 = 109849763, B = 63273463570, arrivals 136/150. -/
theorem cell14_arrivals :
    iter 136 63273463570 = 1 ∧ iter 150 569461172129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63273463570 ↔ P 569461172129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 63273463570 = iter 149 569461172129 := by
  decide +kernel
/-- Cell 16 at j = 3352: u = 27811 + 3352*131072 = 439381155, B = 253083545362, arrivals 157/222. -/
theorem cell16_arrivals :
    iter 157 253083545362 = 1 ∧ iter 222 2277751908257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253083545362 ↔ P 2277751908257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 253083545362 ≠ iter k 2277751908257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3352: u = 224419 + 3352*262144 = 878931107, B = 506264317714, arrivals 139/166. -/
theorem cell17_arrivals :
    iter 139 506264317714 = 1 ∧ iter 166 4556378859425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506264317714 ↔ P 4556378859425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 506264317714 ≠ iter k 4556378859425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3352: u = 93347 + 3352*524288 = 1757506723, B = 1012323872530, arrivals 178/170. -/
theorem cell18_arrivals :
    iter 178 1012323872530 = 1 ∧ iter 170 9110914852769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012323872530 ↔ P 9110914852769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 1012323872530 = iter 177 9110914852769 := by
  decide +kernel
/-- Cell 28 at j = 3352: u = 409824419 + 3352*452984832 = 1518814981283, B = 874837429219090, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 874837429219090 = 1 ∧ iter 229 7873536862971809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874837429219090 ↔ P 7873536862971809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 115595620841. -/
theorem cell28_meet : iter 43 874837429219090 = iter 43 7873536862971809 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3352: [2, 3, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15450130 ≠ iter k 139051169 ∧
    iter k 30898450 ≠ iter k 278086049 ∧
    iter k 7909043986 ≠ iter k 71181395873 ∧
    iter k 253083545362 ≠ iter k 2277751908257 ∧
    iter k 506264317714 ≠ iter k 4556378859425 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3352

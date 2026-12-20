set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 394.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 394, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 394 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 394.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ394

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










/-- Cell 0 at j = 394: u = 0 + 394*2 = 788, B = 453970, arrivals 49/49. -/
theorem cell0_arrivals :
    iter 49 453970 = 1 ∧ iter 49 4085729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453970 ↔ P 4085729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 3413. -/
theorem cell0_meet : iter 34 453970 = iter 34 4085729 := by
  decide +kernel
/-- Cell 1 at j = 394: u = 1 + 394*4 = 1577, B = 908434, arrivals 131/85. -/
theorem cell1_arrivals :
    iter 131 908434 = 1 ∧ iter 85 8175905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908434 ↔ P 8175905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 908434 = iter 130 8175905 := by
  decide +kernel
/-- Cell 2 at j = 394: u = 7 + 394*8 = 3159, B = 1819666, arrivals 67/113. -/
theorem cell2_arrivals :
    iter 67 1819666 = 1 ∧ iter 113 16376993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1819666 ↔ P 16376993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 1819666 = iter 112 16376993 := by
  decide +kernel
/-- Cell 3 at j = 394: u = 11 + 394*16 = 6315, B = 3637522, arrivals 106/152. -/
theorem cell3_arrivals :
    iter 106 3637522 = 1 ∧ iter 152 32737697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3637522 ↔ P 32737697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 3637522 = iter 151 32737697 := by
  decide +kernel
/-- Cell 4 at j = 394: u = 19 + 394*32 = 12627, B = 7273234, arrivals 134/80. -/
theorem cell4_arrivals :
    iter 134 7273234 = 1 ∧ iter 80 65459105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7273234 ↔ P 65459105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 7273234 = iter 133 65459105 := by
  decide +kernel
/-- Cell 5 at j = 394: u = 3 + 394*64 = 25219, B = 14526226, arrivals 89/116. -/
theorem cell5_arrivals :
    iter 89 14526226 = 1 ∧ iter 116 130736033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14526226 ↔ P 130736033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 14526226 ≠ iter k 130736033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 394: u = 99 + 394*128 = 50531, B = 29105938, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 29105938 = 1 ∧ iter 155 261953441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29105938 ↔ P 261953441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 62, value 3899. -/
theorem cell6_meet : iter 62 29105938 = iter 62 261953441 := by
  decide +kernel
/-- Cell 7 at j = 394: u = 35 + 394*256 = 100899, B = 58117906, arrivals 194/91. -/
theorem cell7_arrivals :
    iter 194 58117906 = 1 ∧ iter 91 523061153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58117906 ↔ P 523061153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 58117906 ≠ iter k 523061153 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 394: u = 419 + 394*512 = 202147, B = 116436754, arrivals 222/138. -/
theorem cell8_arrivals :
    iter 222 116436754 = 1 ∧ iter 138 1047930785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116436754 ↔ P 1047930785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 221, value 2. -/
theorem cell8_meet : iter 221 116436754 = iter 221 1047930785 := by
  decide +kernel
/-- Cell 9 at j = 394: u = 675 + 394*1024 = 404131, B = 232779538, arrivals 204/158. -/
theorem cell9_arrivals :
    iter 204 232779538 = 1 ∧ iter 158 2095015841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232779538 ↔ P 2095015841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 203, value 2. -/
theorem cell9_meet : iter 203 232779538 = iter 203 2095015841 := by
  decide +kernel
/-- Cell 10 at j = 394: u = 163 + 394*2048 = 807075, B = 464875282, arrivals 178/178. -/
theorem cell10_arrivals :
    iter 178 464875282 = 1 ∧ iter 178 4183877537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464875282 ↔ P 4183877537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 78, value 1514720. -/
theorem cell10_meet : iter 78 464875282 = iter 78 4183877537 := by
  decide +kernel
/-- Cell 11 at j = 394: u = 1187 + 394*4096 = 1615011, B = 930246418, arrivals 136/198. -/
theorem cell11_arrivals :
    iter 136 930246418 = 1 ∧ iter 198 8372217761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930246418 ↔ P 8372217761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 930246418 = iter 197 8372217761 := by
  decide +kernel
/-- Cell 12 at j = 394: u = 7331 + 394*8192 = 3234979, B = 1863347986, arrivals 199/169. -/
theorem cell12_arrivals :
    iter 199 1863347986 = 1 ∧ iter 169 16770131873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1863347986 ↔ P 16770131873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 1863347986 = iter 198 16770131873 := by
  decide +kernel
/-- Cell 13 at j = 394: u = 3235 + 394*16384 = 6458531, B = 3720113938, arrivals 208/170. -/
theorem cell13_arrivals :
    iter 208 3720113938 = 1 ∧ iter 170 33481025441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3720113938 ↔ P 33481025441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 3720113938 = iter 207 33481025441 := by
  decide +kernel
/-- Cell 14 at j = 394: u = 11427 + 394*32768 = 12922019, B = 7443083026, arrivals 117/209. -/
theorem cell14_arrivals :
    iter 117 7443083026 = 1 ∧ iter 209 66987747233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7443083026 ↔ P 66987747233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 7443083026 = iter 208 66987747233 := by
  decide +kernel
/-- Cell 16 at j = 394: u = 27811 + 394*131072 = 51670179, B = 29762023186, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 29762023186 = 1 ∧ iter 203 267858208673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29762023186 ↔ P 267858208673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 143, value 182. -/
theorem cell16_meet : iter 143 29762023186 = iter 143 267858208673 := by
  decide +kernel
/-- Cell 17 at j = 394: u = 224419 + 394*262144 = 103509155, B = 59621273362, arrivals 204/242. -/
theorem cell17_arrivals :
    iter 204 59621273362 = 1 ∧ iter 242 536591460257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59621273362 ↔ P 536591460257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 59621273362 = iter 241 536591460257 := by
  decide +kernel
/-- Cell 18 at j = 394: u = 93347 + 394*524288 = 206662819, B = 119037783826, arrivals 213/205. -/
theorem cell18_arrivals :
    iter 213 119037783826 = 1 ∧ iter 205 1071340054433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119037783826 ↔ P 1071340054433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 119037783826 = iter 212 1071340054433 := by
  decide +kernel
/-- Cell 28 at j = 394: u = 409824419 + 394*452984832 = 178885848227, B = 103038248578834, arrivals 164/180. -/
theorem cell28_arrivals :
    iter 164 103038248578834 = 1 ∧ iter 180 927344237209505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103038248578834 ↔ P 927344237209505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 179, value 2. -/
theorem cell28_meet : iter 179 103038248578834 = iter 179 927344237209505 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 394: [5, 7]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14526226 ≠ iter k 130736033 ∧
    iter k 58117906 ≠ iter k 523061153 :=
  ⟨cell5_never_meet k, cell7_never_meet k⟩

end GuardedOutstandingJ394

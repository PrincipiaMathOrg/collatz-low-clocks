set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3506.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3506, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3506 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3506.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3506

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










/-- Cell 0 at j = 3506: u = 0 + 3506*2 = 7012, B = 4038994, arrivals 168/130. -/
theorem cell0_arrivals :
    iter 168 4038994 = 1 ∧ iter 130 36350945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4038994 ↔ P 36350945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4038994 = iter 167 36350945 := by
  decide +kernel
/-- Cell 1 at j = 3506: u = 1 + 3506*4 = 14025, B = 8078482, arrivals 123/66. -/
theorem cell1_arrivals :
    iter 123 8078482 = 1 ∧ iter 66 72706337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8078482 ↔ P 72706337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8078482 ≠ iter k 72706337 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3506: u = 7 + 3506*8 = 28055, B = 16159762, arrivals 151/216. -/
theorem cell2_arrivals :
    iter 151 16159762 = 1 ∧ iter 216 145437857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16159762 ↔ P 145437857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16159762 ≠ iter k 145437857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3506: u = 11 + 3506*16 = 56107, B = 32317714, arrivals 209/95. -/
theorem cell3_arrivals :
    iter 209 32317714 = 1 ∧ iter 95 290859425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32317714 ↔ P 290859425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 208, value 2. -/
theorem cell3_meet : iter 208 32317714 = iter 208 290859425 := by
  decide +kernel
/-- Cell 4 at j = 3506: u = 19 + 3506*32 = 112211, B = 64633618, arrivals 69/218. -/
theorem cell4_arrivals :
    iter 69 64633618 = 1 ∧ iter 218 581702561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64633618 ↔ P 581702561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64633618 ≠ iter k 581702561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3506: u = 3 + 3506*64 = 224387, B = 129246994, arrivals 135/211. -/
theorem cell5_arrivals :
    iter 135 129246994 = 1 ∧ iter 211 1163222945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129246994 ↔ P 1163222945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 210, value 2. -/
theorem cell5_meet : iter 210 129246994 = iter 210 1163222945 := by
  decide +kernel
/-- Cell 6 at j = 3506: u = 99 + 3506*128 = 448867, B = 258547474, arrivals 98/136. -/
theorem cell6_arrivals :
    iter 98 258547474 = 1 ∧ iter 136 2326927265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258547474 ↔ P 2326927265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 258547474 = iter 135 2326927265 := by
  decide +kernel
/-- Cell 7 at j = 3506: u = 35 + 3506*256 = 897571, B = 517000978, arrivals 99/156. -/
theorem cell7_arrivals :
    iter 99 517000978 = 1 ∧ iter 156 4653008801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517000978 ↔ P 4653008801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 517000978 ≠ iter k 4653008801 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3506: u = 419 + 3506*512 = 1795491, B = 1034202898, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1034202898 = 1 ∧ iter 100 9307826081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034202898 ↔ P 9307826081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 174718802. -/
theorem cell8_meet : iter 20 1034202898 = iter 20 9307826081 := by
  decide +kernel
/-- Cell 9 at j = 3506: u = 675 + 3506*1024 = 3590819, B = 2068311826, arrivals 177/158. -/
theorem cell9_arrivals :
    iter 177 2068311826 = 1 ∧ iter 158 18614806433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2068311826 ↔ P 18614806433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2068311826 ≠ iter k 18614806433 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3506: u = 163 + 3506*2048 = 7180451, B = 4135939858, arrivals 140/105. -/
theorem cell10_arrivals :
    iter 140 4135939858 = 1 ∧ iter 105 37223458721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4135939858 ↔ P 37223458721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4135939858 ≠ iter k 37223458721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3506: u = 1187 + 3506*4096 = 14361763, B = 8272375570, arrivals 179/236. -/
theorem cell11_arrivals :
    iter 179 8272375570 = 1 ∧ iter 236 74451380129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8272375570 ↔ P 74451380129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8272375570 ≠ iter k 74451380129 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3506: u = 7331 + 3506*8192 = 28728483, B = 16547606290, arrivals 77/218. -/
theorem cell12_arrivals :
    iter 77 16547606290 = 1 ∧ iter 218 148928456609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16547606290 ↔ P 148928456609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16547606290 ≠ iter k 148928456609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3506: u = 3235 + 3506*16384 = 57445539, B = 33088630546, arrivals 227/227. -/
theorem cell13_arrivals :
    iter 227 33088630546 = 1 ∧ iter 227 297797674913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33088630546 ↔ P 297797674913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 69954041. -/
theorem cell13_meet : iter 39 33088630546 = iter 39 297797674913 := by
  decide +kernel
/-- Cell 14 at j = 3506: u = 11427 + 3506*32768 = 114896035, B = 66180116242, arrivals 144/174. -/
theorem cell14_arrivals :
    iter 144 66180116242 = 1 ∧ iter 174 595621046177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66180116242 ↔ P 595621046177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 66180116242 = iter 173 595621046177 := by
  decide +kernel
/-- Cell 16 at j = 3506: u = 27811 + 3506*131072 = 459566243, B = 264710156050, arrivals 192/260. -/
theorem cell16_arrivals :
    iter 192 264710156050 = 1 ∧ iter 260 2382391404449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264710156050 ↔ P 2382391404449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 259, value 2. -/
theorem cell16_meet : iter 259 264710156050 = iter 259 2382391404449 := by
  decide +kernel
/-- Cell 17 at j = 3506: u = 224419 + 3506*262144 = 919301283, B = 529517539090, arrivals 242/166. -/
theorem cell17_arrivals :
    iter 242 529517539090 = 1 ∧ iter 166 4765657851809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529517539090 ↔ P 4765657851809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 529517539090 = iter 241 4765657851809 := by
  decide +kernel
/-- Cell 18 at j = 3506: u = 93347 + 3506*524288 = 1838247075, B = 1058830315282, arrivals 148/232. -/
theorem cell18_arrivals :
    iter 148 1058830315282 = 1 ∧ iter 232 9529472837537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058830315282 ↔ P 9529472837537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 1058830315282 = iter 231 9529472837537 := by
  decide +kernel
/-- Cell 28 at j = 3506: u = 409824419 + 3506*452984832 = 1588574645411, B = 915018995756818, arrivals 229/248. -/
theorem cell28_arrivals :
    iter 229 915018995756818 = 1 ∧ iter 248 8235170961811361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915018995756818 ↔ P 8235170961811361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 915018995756818 ≠ iter k 8235170961811361 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3506: [1, 2, 4, 7, 9, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8078482 ≠ iter k 72706337 ∧
    iter k 16159762 ≠ iter k 145437857 ∧
    iter k 64633618 ≠ iter k 581702561 ∧
    iter k 517000978 ≠ iter k 4653008801 ∧
    iter k 2068311826 ≠ iter k 18614806433 ∧
    iter k 4135939858 ≠ iter k 37223458721 ∧
    iter k 8272375570 ≠ iter k 74451380129 ∧
    iter k 16547606290 ≠ iter k 148928456609 ∧
    iter k 915018995756818 ≠ iter k 8235170961811361 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3506

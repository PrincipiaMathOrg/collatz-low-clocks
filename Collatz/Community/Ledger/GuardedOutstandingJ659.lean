set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 659.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 659, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 659 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 659.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ659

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










/-- Cell 0 at j = 659: u = 0 + 659*2 = 1318, B = 759250, arrivals 56/137. -/
theorem cell0_arrivals :
    iter 56 759250 = 1 ∧ iter 137 6833249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759250 ↔ P 6833249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 759250 ≠ iter k 6833249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 659: u = 1 + 659*4 = 2637, B = 1518994, arrivals 89/73. -/
theorem cell1_arrivals :
    iter 89 1518994 = 1 ∧ iter 73 13670945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1518994 ↔ P 13670945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 88, value 2. -/
theorem cell1_meet : iter 88 1518994 = iter 88 13670945 := by
  decide +kernel
/-- Cell 2 at j = 659: u = 7 + 659*8 = 5279, B = 3040786, arrivals 147/174. -/
theorem cell2_arrivals :
    iter 147 3040786 = 1 ∧ iter 174 27367073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3040786 ↔ P 27367073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3040786 ≠ iter k 27367073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 659: u = 11 + 659*16 = 10555, B = 6079762, arrivals 91/143. -/
theorem cell3_arrivals :
    iter 91 6079762 = 1 ∧ iter 143 54717857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6079762 ↔ P 54717857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 6079762 = iter 142 54717857 := by
  decide +kernel
/-- Cell 4 at j = 659: u = 19 + 659*32 = 21107, B = 12157714, arrivals 65/130. -/
theorem cell4_arrivals :
    iter 65 12157714 = 1 ∧ iter 130 109419425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12157714 ↔ P 109419425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12157714 ≠ iter k 109419425 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 659: u = 3 + 659*64 = 42179, B = 24295186, arrivals 134/142. -/
theorem cell5_arrivals :
    iter 134 24295186 = 1 ∧ iter 142 218656673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24295186 ↔ P 218656673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 24295186 = iter 141 218656673 := by
  decide +kernel
/-- Cell 6 at j = 659: u = 99 + 659*128 = 84451, B = 48643858, arrivals 113/170. -/
theorem cell6_arrivals :
    iter 113 48643858 = 1 ∧ iter 170 437794721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48643858 ↔ P 437794721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 48643858 ≠ iter k 437794721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 659: u = 35 + 659*256 = 168739, B = 97193746, arrivals 236/236. -/
theorem cell7_arrivals :
    iter 236 97193746 = 1 ∧ iter 236 874743713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97193746 ↔ P 874743713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 32839931. -/
theorem cell7_meet : iter 19 97193746 = iter 19 874743713 := by
  decide +kernel
/-- Cell 8 at j = 659: u = 419 + 659*512 = 337827, B = 194588434, arrivals 99/115. -/
theorem cell8_arrivals :
    iter 99 194588434 = 1 ∧ iter 115 1751295905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194588434 ↔ P 1751295905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 114, value 2. -/
theorem cell8_meet : iter 114 194588434 = iter 114 1751295905 := by
  decide +kernel
/-- Cell 9 at j = 659: u = 675 + 659*1024 = 675491, B = 389082898, arrivals 154/135. -/
theorem cell9_arrivals :
    iter 154 389082898 = 1 ∧ iter 135 3501746081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389082898 ↔ P 3501746081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 389082898 ≠ iter k 3501746081 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 659: u = 163 + 659*2048 = 1349795, B = 777482002, arrivals 66/166. -/
theorem cell10_arrivals :
    iter 66 777482002 = 1 ∧ iter 166 6997338017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777482002 ↔ P 6997338017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 777482002 = iter 165 6997338017 := by
  decide +kernel
/-- Cell 11 at j = 659: u = 1187 + 659*4096 = 2700451, B = 1555459858, arrivals 83/167. -/
theorem cell11_arrivals :
    iter 83 1555459858 = 1 ∧ iter 167 13999138721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1555459858 ↔ P 13999138721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 1555459858 = iter 166 13999138721 := by
  decide +kernel
/-- Cell 12 at j = 659: u = 7331 + 659*8192 = 5405859, B = 3113774866, arrivals 176/176. -/
theorem cell12_arrivals :
    iter 176 3113774866 = 1 ∧ iter 176 28023973793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3113774866 ↔ P 28023973793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 69, value 791741. -/
theorem cell12_meet : iter 69 3113774866 = iter 69 28023973793 := by
  decide +kernel
/-- Cell 13 at j = 659: u = 3235 + 659*16384 = 10800291, B = 6220967698, arrivals 280/280. -/
theorem cell13_arrivals :
    iter 280 6220967698 = 1 ∧ iter 280 55988709281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6220967698 ↔ P 55988709281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 4161377. -/
theorem cell13_meet : iter 47 6220967698 = iter 47 55988709281 := by
  decide +kernel
/-- Cell 14 at j = 659: u = 11427 + 659*32768 = 21605539, B = 12444790546, arrivals 140/178. -/
theorem cell14_arrivals :
    iter 140 12444790546 = 1 ∧ iter 178 112003114913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12444790546 ↔ P 112003114913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 12444790546 = iter 177 112003114913 := by
  decide +kernel
/-- Cell 16 at j = 659: u = 27811 + 659*131072 = 86404259, B = 49768853266, arrivals 188/156. -/
theorem cell16_arrivals :
    iter 188 49768853266 = 1 ∧ iter 156 447919679393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49768853266 ↔ P 447919679393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 187, value 2. -/
theorem cell16_meet : iter 187 49768853266 = iter 187 447919679393 := by
  decide +kernel
/-- Cell 17 at j = 659: u = 224419 + 659*262144 = 172977315, B = 99634933522, arrivals 108/173. -/
theorem cell17_arrivals :
    iter 108 99634933522 = 1 ∧ iter 173 896714401697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99634933522 ↔ P 896714401697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 99634933522 ≠ iter k 896714401697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 659: u = 93347 + 659*524288 = 345599139, B = 199065104146, arrivals 182/247. -/
theorem cell18_arrivals :
    iter 182 199065104146 = 1 ∧ iter 247 1791585937313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199065104146 ↔ P 1791585937313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 199065104146 ≠ iter k 1791585937313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 659: u = 409824419 + 659*452984832 = 298926828707, B = 172181853335314, arrivals 271/130. -/
theorem cell28_arrivals :
    iter 271 172181853335314 = 1 ∧ iter 130 1549636680017825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172181853335314 ↔ P 1549636680017825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 172181853335314 ≠ iter k 1549636680017825 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 659: [0, 2, 4, 6, 9, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 759250 ≠ iter k 6833249 ∧
    iter k 3040786 ≠ iter k 27367073 ∧
    iter k 12157714 ≠ iter k 109419425 ∧
    iter k 48643858 ≠ iter k 437794721 ∧
    iter k 389082898 ≠ iter k 3501746081 ∧
    iter k 99634933522 ≠ iter k 896714401697 ∧
    iter k 199065104146 ≠ iter k 1791585937313 ∧
    iter k 172181853335314 ≠ iter k 1549636680017825 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ659

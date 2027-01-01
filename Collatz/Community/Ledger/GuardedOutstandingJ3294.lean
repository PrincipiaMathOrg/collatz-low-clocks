set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3294.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3294, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3294 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3294.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3294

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










/-- Cell 0 at j = 3294: u = 0 + 3294*2 = 6588, B = 3794770, arrivals 76/87. -/
theorem cell0_arrivals :
    iter 76 3794770 = 1 ∧ iter 87 34152929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3794770 ↔ P 34152929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3794770 ≠ iter k 34152929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3294: u = 1 + 3294*4 = 13177, B = 7590034, arrivals 161/161. -/
theorem cell1_arrivals :
    iter 161 7590034 = 1 ∧ iter 161 68310305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7590034 ↔ P 68310305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 58, value 48797. -/
theorem cell1_meet : iter 58 7590034 = iter 58 68310305 := by
  decide +kernel
/-- Cell 2 at j = 3294: u = 7 + 3294*8 = 26359, B = 15182866, arrivals 162/105. -/
theorem cell2_arrivals :
    iter 162 15182866 = 1 ∧ iter 105 136645793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15182866 ↔ P 136645793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15182866 ≠ iter k 136645793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3294: u = 11 + 3294*16 = 52715, B = 30363922, arrivals 74/163. -/
theorem cell3_arrivals :
    iter 74 30363922 = 1 ∧ iter 163 273275297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30363922 ↔ P 273275297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30363922 ≠ iter k 273275297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3294: u = 19 + 3294*32 = 105427, B = 60726034, arrivals 183/75. -/
theorem cell4_arrivals :
    iter 183 60726034 = 1 ∧ iter 75 546534305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60726034 ↔ P 546534305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 60726034 = iter 182 546534305 := by
  decide +kernel
/-- Cell 5 at j = 3294: u = 3 + 3294*64 = 210819, B = 121431826, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 121431826 = 1 ∧ iter 108 1092886433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121431826 ↔ P 1092886433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 73190. -/
theorem cell5_meet : iter 63 121431826 = iter 63 1092886433 := by
  decide +kernel
/-- Cell 6 at j = 3294: u = 99 + 3294*128 = 421731, B = 242917138, arrivals 128/177. -/
theorem cell6_arrivals :
    iter 128 242917138 = 1 ∧ iter 177 2186254241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242917138 ↔ P 2186254241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 242917138 ≠ iter k 2186254241 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3294: u = 35 + 3294*256 = 843299, B = 485740306, arrivals 94/148. -/
theorem cell7_arrivals :
    iter 94 485740306 = 1 ∧ iter 148 4371662753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485740306 ↔ P 4371662753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 147, value 2. -/
theorem cell7_meet : iter 147 485740306 = iter 147 4371662753 := by
  decide +kernel
/-- Cell 8 at j = 3294: u = 419 + 3294*512 = 1686947, B = 971681554, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 971681554 = 1 ∧ iter 95 8745133985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971681554 ↔ P 8745133985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 109437608. -/
theorem cell8_meet : iter 19 971681554 = iter 19 8745133985 := by
  decide +kernel
/-- Cell 9 at j = 3294: u = 675 + 3294*1024 = 3373731, B = 1943269138, arrivals 164/169. -/
theorem cell9_arrivals :
    iter 164 1943269138 = 1 ∧ iter 169 17489422241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1943269138 ↔ P 17489422241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1943269138 ≠ iter k 17489422241 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3294: u = 163 + 3294*2048 = 6746275, B = 3885854482, arrivals 170/189. -/
theorem cell10_arrivals :
    iter 170 3885854482 = 1 ∧ iter 189 34972690337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3885854482 ↔ P 34972690337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3885854482 ≠ iter k 34972690337 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3294: u = 1187 + 3294*4096 = 13493411, B = 7772204818, arrivals 190/152. -/
theorem cell11_arrivals :
    iter 190 7772204818 = 1 ∧ iter 152 69949843361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7772204818 ↔ P 69949843361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 7772204818 = iter 189 69949843361 := by
  decide +kernel
/-- Cell 12 at j = 3294: u = 7331 + 3294*8192 = 26991779, B = 15547264786, arrivals 153/153. -/
theorem cell12_arrivals :
    iter 153 15547264786 = 1 ∧ iter 153 139925383073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15547264786 ↔ P 139925383073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 37, value 14608496. -/
theorem cell12_meet : iter 37 15547264786 = iter 37 139925383073 := by
  decide +kernel
/-- Cell 13 at j = 3294: u = 3235 + 3294*16384 = 53972131, B = 31087947538, arrivals 192/192. -/
theorem cell13_arrivals :
    iter 192 31087947538 = 1 ∧ iter 192 279791527841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31087947538 ↔ P 279791527841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 295759412. -/
theorem cell13_meet : iter 40 31087947538 = iter 40 279791527841 := by
  decide +kernel
/-- Cell 14 at j = 3294: u = 11427 + 3294*32768 = 107949219, B = 62178750226, arrivals 193/201. -/
theorem cell14_arrivals :
    iter 193 62178750226 = 1 ∧ iter 201 559608752033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62178750226 ↔ P 559608752033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 62178750226 = iter 200 559608752033 := by
  decide +kernel
/-- Cell 16 at j = 3294: u = 27811 + 3294*131072 = 431778979, B = 248704691986, arrivals 103/268. -/
theorem cell16_arrivals :
    iter 103 248704691986 = 1 ∧ iter 268 2238342227873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248704691986 ↔ P 2238342227873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 248704691986 ≠ iter k 2238342227873 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3294: u = 224419 + 3294*262144 = 863726755, B = 497506610962, arrivals 120/139. -/
theorem cell17_arrivals :
    iter 120 497506610962 = 1 ∧ iter 139 4477559498657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497506610962 ↔ P 4477559498657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 497506610962 ≠ iter k 4477559498657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3294: u = 93347 + 3294*524288 = 1727098019, B = 994808459026, arrivals 197/159. -/
theorem cell18_arrivals :
    iter 197 994808459026 = 1 ∧ iter 159 8953276131233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994808459026 ↔ P 8953276131233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 994808459026 = iter 196 8953276131233 := by
  decide +kernel
/-- Cell 28 at j = 3294: u = 409824419 + 3294*452984832 = 1492541861027, B = 859704111951634, arrivals 202/248. -/
theorem cell28_arrivals :
    iter 202 859704111951634 = 1 ∧ iter 248 7737337007564705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859704111951634 ↔ P 7737337007564705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 859704111951634 = iter 247 7737337007564705 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3294: [0, 2, 3, 6, 9, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3794770 ≠ iter k 34152929 ∧
    iter k 15182866 ≠ iter k 136645793 ∧
    iter k 30363922 ≠ iter k 273275297 ∧
    iter k 242917138 ≠ iter k 2186254241 ∧
    iter k 1943269138 ≠ iter k 17489422241 ∧
    iter k 3885854482 ≠ iter k 34972690337 ∧
    iter k 248704691986 ≠ iter k 2238342227873 ∧
    iter k 497506610962 ≠ iter k 4477559498657 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3294

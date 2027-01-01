set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3419.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3419, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3419 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3419.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3419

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










/-- Cell 0 at j = 3419: u = 0 + 3419*2 = 6838, B = 3938770, arrivals 130/122. -/
theorem cell0_arrivals :
    iter 130 3938770 = 1 ∧ iter 122 35448929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3938770 ↔ P 35448929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 3938770 = iter 129 35448929 := by
  decide +kernel
/-- Cell 1 at j = 3419: u = 1 + 3419*4 = 13677, B = 7878034, arrivals 161/50. -/
theorem cell1_arrivals :
    iter 161 7878034 = 1 ∧ iter 50 70902305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7878034 ↔ P 70902305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7878034 ≠ iter k 70902305 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3419: u = 7 + 3419*8 = 27359, B = 15758866, arrivals 105/132. -/
theorem cell2_arrivals :
    iter 105 15758866 = 1 ∧ iter 132 141829793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15758866 ↔ P 141829793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15758866 ≠ iter k 141829793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3419: u = 11 + 3419*16 = 54715, B = 31515922, arrivals 163/101. -/
theorem cell3_arrivals :
    iter 163 31515922 = 1 ∧ iter 101 283643297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31515922 ↔ P 283643297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 31515922 = iter 162 283643297 := by
  decide +kernel
/-- Cell 4 at j = 3419: u = 19 + 3419*32 = 109427, B = 63030034, arrivals 172/172. -/
theorem cell4_arrivals :
    iter 172 63030034 = 1 ∧ iter 172 567270305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63030034 ↔ P 567270305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 162, value 11. -/
theorem cell4_meet : iter 162 63030034 = iter 162 567270305 := by
  decide +kernel
/-- Cell 5 at j = 3419: u = 3 + 3419*64 = 218819, B = 126039826, arrivals 119/127. -/
theorem cell5_arrivals :
    iter 119 126039826 = 1 ∧ iter 127 1134358433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126039826 ↔ P 1134358433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 126039826 = iter 126 1134358433 := by
  decide +kernel
/-- Cell 6 at j = 3419: u = 99 + 3419*128 = 437731, B = 252133138, arrivals 104/193. -/
theorem cell6_arrivals :
    iter 104 252133138 = 1 ∧ iter 193 2269198241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252133138 ↔ P 2269198241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 252133138 ≠ iter k 2269198241 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3419: u = 35 + 3419*256 = 875299, B = 504172306, arrivals 194/175. -/
theorem cell7_arrivals :
    iter 194 504172306 = 1 ∧ iter 175 4537550753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504172306 ↔ P 4537550753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 504172306 ≠ iter k 4537550753 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3419: u = 419 + 3419*512 = 1750947, B = 1008545554, arrivals 206/122. -/
theorem cell8_arrivals :
    iter 206 1008545554 = 1 ∧ iter 122 9076909985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008545554 ↔ P 9076909985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 205, value 2. -/
theorem cell8_meet : iter 205 1008545554 = iter 205 9076909985 := by
  decide +kernel
/-- Cell 9 at j = 3419: u = 675 + 3419*1024 = 3501731, B = 2016997138, arrivals 93/139. -/
theorem cell9_arrivals :
    iter 93 2016997138 = 1 ∧ iter 139 18152974241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2016997138 ↔ P 18152974241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 2016997138 = iter 138 18152974241 := by
  decide +kernel
/-- Cell 10 at j = 3419: u = 163 + 3419*2048 = 7002275, B = 4033310482, arrivals 178/170. -/
theorem cell10_arrivals :
    iter 178 4033310482 = 1 ∧ iter 170 36299794337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4033310482 ↔ P 36299794337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4033310482 = iter 177 36299794337 := by
  decide +kernel
/-- Cell 11 at j = 3419: u = 1187 + 3419*4096 = 14005411, B = 8067116818, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 8067116818 = 1 ∧ iter 141 72604051361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8067116818 ↔ P 72604051361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 3597545. -/
theorem cell11_meet : iter 46 8067116818 = iter 46 72604051361 := by
  decide +kernel
/-- Cell 12 at j = 3419: u = 7331 + 3419*8192 = 28015779, B = 16137088786, arrivals 180/191. -/
theorem cell12_arrivals :
    iter 180 16137088786 = 1 ∧ iter 191 145233799073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16137088786 ↔ P 145233799073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16137088786 ≠ iter k 145233799073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3419: u = 3235 + 3419*16384 = 56020131, B = 32267595538, arrivals 143/200. -/
theorem cell13_arrivals :
    iter 143 32267595538 = 1 ∧ iter 200 290408359841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32267595538 ↔ P 290408359841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32267595538 ≠ iter k 290408359841 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3419: u = 11427 + 3419*32768 = 112045219, B = 64538046226, arrivals 144/174. -/
theorem cell14_arrivals :
    iter 144 64538046226 = 1 ∧ iter 174 580842416033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64538046226 ↔ P 580842416033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 64538046226 = iter 173 580842416033 := by
  decide +kernel
/-- Cell 16 at j = 3419: u = 27811 + 3419*131072 = 448162979, B = 258141875986, arrivals 260/260. -/
theorem cell16_arrivals :
    iter 260 258141875986 = 1 ∧ iter 260 2323276883873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258141875986 ↔ P 2323276883873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 511062059. -/
theorem cell16_meet : iter 28 258141875986 = iter 28 2323276883873 := by
  decide +kernel
/-- Cell 17 at j = 3419: u = 224419 + 3419*262144 = 896494755, B = 516380978962, arrivals 215/215. -/
theorem cell17_arrivals :
    iter 215 516380978962 = 1 ∧ iter 215 4647428810657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516380978962 ↔ P 4647428810657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 92, value 8318234. -/
theorem cell17_meet : iter 92 516380978962 = iter 92 4647428810657 := by
  decide +kernel
/-- Cell 18 at j = 3419: u = 93347 + 3419*524288 = 1792634019, B = 1032557195026, arrivals 140/148. -/
theorem cell18_arrivals :
    iter 140 1032557195026 = 1 ∧ iter 148 9293014755233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032557195026 ↔ P 9293014755233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 2. -/
theorem cell18_meet : iter 147 1032557195026 = iter 147 9293014755233 := by
  decide +kernel
/-- Cell 28 at j = 3419: u = 409824419 + 3419*452984832 = 1549164965027, B = 892319019855634, arrivals 202/359. -/
theorem cell28_arrivals :
    iter 202 892319019855634 = 1 ∧ iter 359 8030871178700705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892319019855634 ↔ P 8030871178700705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 892319019855634 ≠ iter k 8030871178700705 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3419: [1, 2, 6, 7, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7878034 ≠ iter k 70902305 ∧
    iter k 15758866 ≠ iter k 141829793 ∧
    iter k 252133138 ≠ iter k 2269198241 ∧
    iter k 504172306 ≠ iter k 4537550753 ∧
    iter k 16137088786 ≠ iter k 145233799073 ∧
    iter k 32267595538 ≠ iter k 290408359841 ∧
    iter k 892319019855634 ≠ iter k 8030871178700705 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3419

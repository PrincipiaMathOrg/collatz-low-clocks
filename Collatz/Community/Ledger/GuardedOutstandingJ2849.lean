set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2849.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2849, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2849 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2849.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2849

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










/-- Cell 0 at j = 2849: u = 0 + 2849*2 = 5698, B = 3282130, arrivals 117/147. -/
theorem cell0_arrivals :
    iter 117 3282130 = 1 ∧ iter 147 29539169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3282130 ↔ P 29539169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 3282130 = iter 146 29539169 := by
  decide +kernel
/-- Cell 1 at j = 2849: u = 1 + 2849*4 = 11397, B = 6564754, arrivals 118/110. -/
theorem cell1_arrivals :
    iter 118 6564754 = 1 ∧ iter 110 59082785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6564754 ↔ P 59082785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6564754 = iter 117 59082785 := by
  decide +kernel
/-- Cell 2 at j = 2849: u = 7 + 2849*8 = 22799, B = 13132306, arrivals 65/130. -/
theorem cell2_arrivals :
    iter 65 13132306 = 1 ∧ iter 130 118190753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13132306 ↔ P 118190753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13132306 ≠ iter k 118190753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2849: u = 11 + 2849*16 = 45595, B = 26262802, arrivals 204/204. -/
theorem cell3_arrivals :
    iter 204 26262802 = 1 ∧ iter 204 236365217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26262802 ↔ P 236365217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 8994773. -/
theorem cell3_meet : iter 38 26262802 = iter 38 236365217 := by
  decide +kernel
/-- Cell 4 at j = 2849: u = 19 + 2849*32 = 91187, B = 52523794, arrivals 140/102. -/
theorem cell4_arrivals :
    iter 140 52523794 = 1 ∧ iter 102 472714145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52523794 ↔ P 472714145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 52523794 = iter 139 472714145 := by
  decide +kernel
/-- Cell 5 at j = 2849: u = 3 + 2849*64 = 182339, B = 105027346, arrivals 117/141. -/
theorem cell5_arrivals :
    iter 117 105027346 = 1 ∧ iter 141 945246113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105027346 ↔ P 945246113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 105027346 = iter 140 945246113 := by
  decide +kernel
/-- Cell 6 at j = 2849: u = 99 + 2849*128 = 364771, B = 210108178, arrivals 150/142. -/
theorem cell6_arrivals :
    iter 150 210108178 = 1 ∧ iter 142 1890973601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210108178 ↔ P 1890973601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 210108178 = iter 149 1890973601 := by
  decide +kernel
/-- Cell 7 at j = 2849: u = 35 + 2849*256 = 729379, B = 420122386, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 420122386 = 1 ∧ iter 170 3781101473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420122386 ↔ P 3781101473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 63089516. -/
theorem cell7_meet : iter 17 420122386 = iter 17 3781101473 := by
  decide +kernel
/-- Cell 8 at j = 2849: u = 419 + 2849*512 = 1459107, B = 840445714, arrivals 209/209. -/
theorem cell8_arrivals :
    iter 209 840445714 = 1 ∧ iter 209 7564011425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840445714 ↔ P 7564011425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 106489019. -/
theorem cell8_meet : iter 22 840445714 = iter 22 7564011425 := by
  decide +kernel
/-- Cell 9 at j = 2849: u = 675 + 2849*1024 = 2918051, B = 1680797458, arrivals 221/210. -/
theorem cell9_arrivals :
    iter 221 1680797458 = 1 ∧ iter 210 15127177121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1680797458 ↔ P 15127177121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1680797458 ≠ iter k 15127177121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2849: u = 163 + 2849*2048 = 5834915, B = 3360911122, arrivals 157/157. -/
theorem cell10_arrivals :
    iter 157 3360911122 = 1 ∧ iter 157 30248200097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3360911122 ↔ P 30248200097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 89, value 48125. -/
theorem cell10_meet : iter 89 3360911122 = iter 89 30248200097 := by
  decide +kernel
/-- Cell 11 at j = 2849: u = 1187 + 2849*4096 = 11670691, B = 6722318098, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 6722318098 = 1 ∧ iter 166 60500862881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6722318098 ↔ P 60500862881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 18949241. -/
theorem cell11_meet : iter 37 6722318098 = iter 37 60500862881 := by
  decide +kernel
/-- Cell 12 at j = 2849: u = 7331 + 2849*8192 = 23346339, B = 13447491346, arrivals 124/140. -/
theorem cell12_arrivals :
    iter 124 13447491346 = 1 ∧ iter 140 121027422113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13447491346 ↔ P 121027422113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 2. -/
theorem cell12_meet : iter 139 13447491346 = iter 139 121027422113 := by
  decide +kernel
/-- Cell 13 at j = 2849: u = 3235 + 2849*16384 = 46681251, B = 26888400658, arrivals 241/125. -/
theorem cell13_arrivals :
    iter 241 26888400658 = 1 ∧ iter 125 241995605921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26888400658 ↔ P 241995605921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 240, value 2. -/
theorem cell13_meet : iter 240 26888400658 = iter 240 241995605921 := by
  decide +kernel
/-- Cell 14 at j = 2849: u = 11427 + 2849*32768 = 93367459, B = 53779656466, arrivals 188/299. -/
theorem cell14_arrivals :
    iter 188 53779656466 = 1 ∧ iter 299 484016908193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53779656466 ↔ P 484016908193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53779656466 ≠ iter k 484016908193 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2849: u = 27811 + 2849*131072 = 373451939, B = 215108316946, arrivals 114/244. -/
theorem cell16_arrivals :
    iter 114 215108316946 = 1 ∧ iter 244 1935974852513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215108316946 ↔ P 1935974852513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 243, value 2. -/
theorem cell16_meet : iter 243 215108316946 = iter 243 1935974852513 := by
  decide +kernel
/-- Cell 17 at j = 2849: u = 224419 + 2849*262144 = 747072675, B = 430313860882, arrivals 145/145. -/
theorem cell17_arrivals :
    iter 145 430313860882 = 1 ∧ iter 145 3872824747937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430313860882 ↔ P 3872824747937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 100, value 335. -/
theorem cell17_meet : iter 100 430313860882 = iter 100 3872824747937 := by
  decide +kernel
/-- Cell 18 at j = 2849: u = 93347 + 2849*524288 = 1493789859, B = 860422958866, arrivals 130/200. -/
theorem cell18_arrivals :
    iter 130 860422958866 = 1 ∧ iter 200 7743806629793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860422958866 ↔ P 7743806629793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 860422958866 = iter 199 7743806629793 := by
  decide +kernel
/-- Cell 28 at j = 2849: u = 409824419 + 2849*452984832 = 1290963610787, B = 743595039813394, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 743595039813394 = 1 ∧ iter 167 6692355358320545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743595039813394 ↔ P 6692355358320545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 92, value 16431212. -/
theorem cell28_meet : iter 92 743595039813394 = iter 92 6692355358320545 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2849: [2, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13132306 ≠ iter k 118190753 ∧
    iter k 1680797458 ≠ iter k 15127177121 ∧
    iter k 53779656466 ≠ iter k 484016908193 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2849

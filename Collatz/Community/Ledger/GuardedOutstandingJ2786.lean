set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2786.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2786, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2786 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2786.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2786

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










/-- Cell 0 at j = 2786: u = 0 + 2786*2 = 5572, B = 3209554, arrivals 82/174. -/
theorem cell0_arrivals :
    iter 82 3209554 = 1 ∧ iter 174 28885985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3209554 ↔ P 28885985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 173, value 2. -/
theorem cell0_meet : iter 173 3209554 = iter 173 28885985 := by
  decide +kernel
/-- Cell 1 at j = 2786: u = 1 + 2786*4 = 11145, B = 6419602, arrivals 83/129. -/
theorem cell1_arrivals :
    iter 83 6419602 = 1 ∧ iter 129 57776417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6419602 ↔ P 57776417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 6419602 = iter 128 57776417 := by
  decide +kernel
/-- Cell 2 at j = 2786: u = 7 + 2786*8 = 22295, B = 12842002, arrivals 68/157. -/
theorem cell2_arrivals :
    iter 68 12842002 = 1 ∧ iter 157 115578017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12842002 ↔ P 115578017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12842002 ≠ iter k 115578017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2786: u = 11 + 2786*16 = 44587, B = 25682194, arrivals 139/139. -/
theorem cell3_arrivals :
    iter 139 25682194 = 1 ∧ iter 139 231139745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25682194 ↔ P 231139745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 1158311. -/
theorem cell3_meet : iter 33 25682194 = iter 33 231139745 := by
  decide +kernel
/-- Cell 4 at j = 2786: u = 19 + 2786*32 = 89171, B = 51362578, arrivals 75/75. -/
theorem cell4_arrivals :
    iter 75 51362578 = 1 ∧ iter 75 462263201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51362578 ↔ P 462263201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 171596. -/
theorem cell4_meet : iter 32 51362578 = iter 32 462263201 := by
  decide +kernel
/-- Cell 5 at j = 2786: u = 3 + 2786*64 = 178307, B = 102704914, arrivals 141/133. -/
theorem cell5_arrivals :
    iter 141 102704914 = 1 ∧ iter 133 924344225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102704914 ↔ P 924344225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 102704914 = iter 140 924344225 := by
  decide +kernel
/-- Cell 6 at j = 2786: u = 99 + 2786*128 = 356707, B = 205463314, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 205463314 = 1 ∧ iter 123 1849169825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205463314 ↔ P 1849169825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 31275254. -/
theorem cell6_meet : iter 36 205463314 = iter 36 1849169825 := by
  decide +kernel
/-- Cell 7 at j = 2786: u = 35 + 2786*256 = 713251, B = 410832658, arrivals 105/170. -/
theorem cell7_arrivals :
    iter 105 410832658 = 1 ∧ iter 170 3697493921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410832658 ↔ P 3697493921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 410832658 ≠ iter k 3697493921 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2786: u = 419 + 2786*512 = 1426851, B = 821866258, arrivals 74/171. -/
theorem cell8_arrivals :
    iter 74 821866258 = 1 ∧ iter 171 7396796321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821866258 ↔ P 7396796321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 821866258 ≠ iter k 7396796321 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2786: u = 675 + 2786*1024 = 2853539, B = 1643638546, arrivals 191/172. -/
theorem cell9_arrivals :
    iter 191 1643638546 = 1 ∧ iter 172 14792746913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1643638546 ↔ P 14792746913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1643638546 ≠ iter k 14792746913 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2786: u = 163 + 2786*2048 = 5705891, B = 3286593298, arrivals 92/146. -/
theorem cell10_arrivals :
    iter 92 3286593298 = 1 ∧ iter 146 29579339681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3286593298 ↔ P 29579339681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 3286593298 = iter 145 29579339681 := by
  decide +kernel
/-- Cell 11 at j = 2786: u = 1187 + 2786*4096 = 11412643, B = 6573682450, arrivals 166/212. -/
theorem cell11_arrivals :
    iter 166 6573682450 = 1 ∧ iter 212 59163142049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6573682450 ↔ P 59163142049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 6573682450 = iter 211 59163142049 := by
  decide +kernel
/-- Cell 12 at j = 2786: u = 7331 + 2786*8192 = 22830243, B = 13150220050, arrivals 167/148. -/
theorem cell12_arrivals :
    iter 167 13150220050 = 1 ∧ iter 148 118351980449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13150220050 ↔ P 118351980449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13150220050 ≠ iter k 118351980449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2786: u = 3235 + 2786*16384 = 45649059, B = 26293858066, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 26293858066 = 1 ∧ iter 187 236644722593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26293858066 ↔ P 236644722593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 118, value 125. -/
theorem cell13_meet : iter 118 26293858066 = iter 118 236644722593 := by
  decide +kernel
/-- Cell 14 at j = 2786: u = 11427 + 2786*32768 = 91303075, B = 52590571282, arrivals 142/142. -/
theorem cell14_arrivals :
    iter 142 52590571282 = 1 ∧ iter 142 473315141537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52590571282 ↔ P 473315141537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 73, value 3440. -/
theorem cell14_meet : iter 73 52590571282 = iter 73 473315141537 := by
  decide +kernel
/-- Cell 16 at j = 2786: u = 27811 + 2786*131072 = 365194403, B = 210351976210, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 210351976210 = 1 ∧ iter 190 1893167785889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210351976210 ↔ P 1893167785889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 468505073. -/
theorem cell16_meet : iter 31 210351976210 = iter 31 1893167785889 := by
  decide +kernel
/-- Cell 17 at j = 2786: u = 224419 + 2786*262144 = 730557603, B = 420801179410, arrivals 191/256. -/
theorem cell17_arrivals :
    iter 191 420801179410 = 1 ∧ iter 256 3787210614689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420801179410 ↔ P 3787210614689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 420801179410 ≠ iter k 3787210614689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2786: u = 93347 + 2786*524288 = 1460759715, B = 841397595922, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 841397595922 = 1 ∧ iter 192 7572578363297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841397595922 ↔ P 7572578363297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 20. -/
theorem cell18_meet : iter 186 841397595922 = iter 186 7572578363297 := by
  decide +kernel
/-- Cell 28 at j = 2786: u = 409824419 + 2786*452984832 = 1262425566371, B = 727157126229778, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 727157126229778 = 1 ∧ iter 243 6544414136068001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727157126229778 ↔ P 6544414136068001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 224, value 200. -/
theorem cell28_meet : iter 224 727157126229778 = iter 224 6544414136068001 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2786: [2, 7, 8, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12842002 ≠ iter k 115578017 ∧
    iter k 410832658 ≠ iter k 3697493921 ∧
    iter k 821866258 ≠ iter k 7396796321 ∧
    iter k 1643638546 ≠ iter k 14792746913 ∧
    iter k 13150220050 ≠ iter k 118351980449 ∧
    iter k 420801179410 ≠ iter k 3787210614689 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2786

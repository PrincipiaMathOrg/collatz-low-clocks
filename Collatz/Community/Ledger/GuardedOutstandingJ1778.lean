set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1778.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1778, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1778 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1778.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1778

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










/-- Cell 0 at j = 1778: u = 0 + 1778*2 = 3556, B = 2048338, arrivals 72/167. -/
theorem cell0_arrivals :
    iter 72 2048338 = 1 ∧ iter 167 18435041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2048338 ↔ P 18435041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2048338 ≠ iter k 18435041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1778: u = 1 + 1778*4 = 7113, B = 4097170, arrivals 141/76. -/
theorem cell1_arrivals :
    iter 141 4097170 = 1 ∧ iter 76 36874529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4097170 ↔ P 36874529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4097170 ≠ iter k 36874529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1778: u = 7 + 1778*8 = 14231, B = 8197138, arrivals 131/131. -/
theorem cell2_arrivals :
    iter 131 8197138 = 1 ∧ iter 131 73774241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8197138 ↔ P 73774241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 686. -/
theorem cell2_meet : iter 50 8197138 = iter 50 73774241 := by
  decide +kernel
/-- Cell 3 at j = 1778: u = 11 + 1778*16 = 28459, B = 16392466, arrivals 127/170. -/
theorem cell3_arrivals :
    iter 127 16392466 = 1 ∧ iter 170 147532193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16392466 ↔ P 147532193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16392466 ≠ iter k 147532193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1778: u = 19 + 1778*32 = 56915, B = 32783122, arrivals 106/171. -/
theorem cell4_arrivals :
    iter 106 32783122 = 1 ∧ iter 171 295048097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32783122 ↔ P 295048097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32783122 ≠ iter k 295048097 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1778: u = 3 + 1778*64 = 113795, B = 65546002, arrivals 172/172. -/
theorem cell5_arrivals :
    iter 172 65546002 = 1 ∧ iter 172 589914017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65546002 ↔ P 589914017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 5912471. -/
theorem cell5_meet : iter 32 65546002 = iter 32 589914017 := by
  decide +kernel
/-- Cell 6 at j = 1778: u = 99 + 1778*128 = 227683, B = 131145490, arrivals 268/230. -/
theorem cell6_arrivals :
    iter 268 131145490 = 1 ∧ iter 230 1180309409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131145490 ↔ P 1180309409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 267, value 2. -/
theorem cell6_meet : iter 267 131145490 = iter 267 1180309409 := by
  decide +kernel
/-- Cell 7 at j = 1778: u = 35 + 1778*256 = 455203, B = 262197010, arrivals 109/128. -/
theorem cell7_arrivals :
    iter 109 262197010 = 1 ∧ iter 128 2359773089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262197010 ↔ P 2359773089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 262197010 ≠ iter k 2359773089 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1778: u = 419 + 1778*512 = 910755, B = 524594962, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 524594962 = 1 ∧ iter 137 4721354657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524594962 ↔ P 4721354657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 88625360. -/
theorem cell8_meet : iter 20 524594962 = iter 20 4721354657 := by
  decide +kernel
/-- Cell 9 at j = 1778: u = 675 + 1778*1024 = 1821347, B = 1049095954, arrivals 133/138. -/
theorem cell9_arrivals :
    iter 133 1049095954 = 1 ∧ iter 138 9441863585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049095954 ↔ P 9441863585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1049095954 ≠ iter k 9441863585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1778: u = 163 + 1778*2048 = 3641507, B = 2097508114, arrivals 196/134. -/
theorem cell10_arrivals :
    iter 196 2097508114 = 1 ∧ iter 134 18877573025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2097508114 ↔ P 18877573025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 195, value 2. -/
theorem cell10_meet : iter 195 2097508114 = iter 195 18877573025 := by
  decide +kernel
/-- Cell 11 at j = 1778: u = 1187 + 1778*4096 = 7283875, B = 4195512082, arrivals 159/251. -/
theorem cell11_arrivals :
    iter 159 4195512082 = 1 ∧ iter 251 37759608737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4195512082 ↔ P 37759608737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 250, value 2. -/
theorem cell11_meet : iter 250 4195512082 = iter 250 37759608737 := by
  decide +kernel
/-- Cell 12 at j = 1778: u = 7331 + 1778*8192 = 14572707, B = 8393879314, arrivals 198/179. -/
theorem cell12_arrivals :
    iter 198 8393879314 = 1 ∧ iter 179 75544913825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8393879314 ↔ P 75544913825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8393879314 ≠ iter k 75544913825 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1778: u = 3235 + 1778*16384 = 29133987, B = 16781176594, arrivals 137/137. -/
theorem cell13_arrivals :
    iter 137 16781176594 = 1 ∧ iter 137 151030589345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16781176594 ↔ P 151030589345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 106433336. -/
theorem cell13_meet : iter 39 16781176594 = iter 39 151030589345 := by
  decide +kernel
/-- Cell 14 at j = 1778: u = 11427 + 1778*32768 = 58272931, B = 33565208338, arrivals 138/138. -/
theorem cell14_arrivals :
    iter 138 33565208338 = 1 ∧ iter 138 302086875041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33565208338 ↔ P 302086875041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 63, value 749270. -/
theorem cell14_meet : iter 63 33565208338 = iter 63 302086875041 := by
  decide +kernel
/-- Cell 16 at j = 1778: u = 27811 + 1778*131072 = 233073827, B = 134250524434, arrivals 275/183. -/
theorem cell16_arrivals :
    iter 275 134250524434 = 1 ∧ iter 183 1208254719905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134250524434 ↔ P 1208254719905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 274, value 2. -/
theorem cell16_meet : iter 274 134250524434 = iter 274 1208254719905 := by
  decide +kernel
/-- Cell 17 at j = 1778: u = 224419 + 1778*262144 = 466316451, B = 268598275858, arrivals 157/176. -/
theorem cell17_arrivals :
    iter 157 268598275858 = 1 ∧ iter 176 2417384482721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268598275858 ↔ P 2417384482721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 268598275858 ≠ iter k 2417384482721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1778: u = 93347 + 1778*524288 = 932277411, B = 536991788818, arrivals 204/226. -/
theorem cell18_arrivals :
    iter 204 536991788818 = 1 ∧ iter 226 4832926099361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536991788818 ↔ P 4832926099361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 225, value 2. -/
theorem cell18_meet : iter 225 536991788818 = iter 225 4832926099361 := by
  decide +kernel
/-- Cell 28 at j = 1778: u = 409824419 + 1778*452984832 = 805816855715, B = 464150508891922, arrivals 147/147. -/
theorem cell28_arrivals :
    iter 147 464150508891922 = 1 ∧ iter 147 4177354580027297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464150508891922 ↔ P 4177354580027297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 79, value 1422884. -/
theorem cell28_meet : iter 79 464150508891922 = iter 79 4177354580027297 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1778: [0, 1, 3, 4, 7, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2048338 ≠ iter k 18435041 ∧
    iter k 4097170 ≠ iter k 36874529 ∧
    iter k 16392466 ≠ iter k 147532193 ∧
    iter k 32783122 ≠ iter k 295048097 ∧
    iter k 262197010 ≠ iter k 2359773089 ∧
    iter k 1049095954 ≠ iter k 9441863585 ∧
    iter k 8393879314 ≠ iter k 75544913825 ∧
    iter k 268598275858 ≠ iter k 2417384482721 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1778

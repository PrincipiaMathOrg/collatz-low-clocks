set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2530.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2530, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2530 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2530.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2530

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










/-- Cell 0 at j = 2530: u = 0 + 2530*2 = 5060, B = 2914642, arrivals 101/158. -/
theorem cell0_arrivals :
    iter 101 2914642 = 1 ∧ iter 158 26231777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2914642 ↔ P 26231777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2914642 ≠ iter k 26231777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2530: u = 1 + 2530*4 = 10121, B = 5829778, arrivals 102/121. -/
theorem cell1_arrivals :
    iter 102 5829778 = 1 ∧ iter 121 52468001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5829778 ↔ P 52468001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5829778 ≠ iter k 52468001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2530: u = 7 + 2530*8 = 20247, B = 11662354, arrivals 160/103. -/
theorem cell2_arrivals :
    iter 160 11662354 = 1 ∧ iter 103 104961185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11662354 ↔ P 104961185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11662354 ≠ iter k 104961185 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2530: u = 11 + 2530*16 = 40491, B = 23322898, arrivals 180/150. -/
theorem cell3_arrivals :
    iter 180 23322898 = 1 ∧ iter 150 209906081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23322898 ↔ P 209906081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 23322898 = iter 179 209906081 := by
  decide +kernel
/-- Cell 4 at j = 2530: u = 19 + 2530*32 = 80979, B = 46643986, arrivals 143/151. -/
theorem cell4_arrivals :
    iter 143 46643986 = 1 ∧ iter 151 419795873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46643986 ↔ P 419795873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 46643986 = iter 150 419795873 := by
  decide +kernel
/-- Cell 5 at j = 2530: u = 3 + 2530*64 = 161923, B = 93267730, arrivals 71/144. -/
theorem cell5_arrivals :
    iter 71 93267730 = 1 ∧ iter 144 839409569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93267730 ↔ P 839409569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 93267730 ≠ iter k 839409569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2530: u = 99 + 2530*128 = 323939, B = 186588946, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 186588946 = 1 ∧ iter 145 1679300513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186588946 ↔ P 1679300513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 22441268. -/
theorem cell6_meet : iter 30 186588946 = iter 30 1679300513 := by
  decide +kernel
/-- Cell 7 at j = 2530: u = 35 + 2530*256 = 647715, B = 373083922, arrivals 184/192. -/
theorem cell7_arrivals :
    iter 184 373083922 = 1 ∧ iter 192 3357755297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373083922 ↔ P 3357755297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 191, value 2. -/
theorem cell7_meet : iter 191 373083922 = iter 191 3357755297 := by
  decide +kernel
/-- Cell 8 at j = 2530: u = 419 + 2530*512 = 1295779, B = 746368786, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 746368786 = 1 ∧ iter 147 6717319073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746368786 ↔ P 6717319073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 62, value 11108. -/
theorem cell8_meet : iter 62 746368786 = iter 62 6717319073 := by
  decide +kernel
/-- Cell 9 at j = 2530: u = 675 + 2530*1024 = 2591395, B = 1492643602, arrivals 148/129. -/
theorem cell9_arrivals :
    iter 148 1492643602 = 1 ∧ iter 129 13433792417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1492643602 ↔ P 13433792417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1492643602 ≠ iter k 13433792417 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2530: u = 163 + 2530*2048 = 5181603, B = 2984603410, arrivals 187/157. -/
theorem cell10_arrivals :
    iter 187 2984603410 = 1 ∧ iter 157 26861430689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2984603410 ↔ P 26861430689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 2984603410 = iter 186 26861430689 := by
  decide +kernel
/-- Cell 11 at j = 2530: u = 1187 + 2530*4096 = 10364067, B = 5969702674, arrivals 196/142. -/
theorem cell11_arrivals :
    iter 196 5969702674 = 1 ∧ iter 142 53727324065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5969702674 ↔ P 53727324065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 195, value 2. -/
theorem cell11_meet : iter 195 5969702674 = iter 195 53727324065 := by
  decide +kernel
/-- Cell 12 at j = 2530: u = 7331 + 2530*8192 = 20733091, B = 11942260498, arrivals 127/127. -/
theorem cell12_arrivals :
    iter 127 11942260498 = 1 ∧ iter 127 107480344481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11942260498 ↔ P 107480344481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 84, value 67556. -/
theorem cell12_meet : iter 84 11942260498 = iter 84 107480344481 := by
  decide +kernel
/-- Cell 13 at j = 2530: u = 3235 + 2530*16384 = 41454755, B = 23877938962, arrivals 114/198. -/
theorem cell13_arrivals :
    iter 114 23877938962 = 1 ∧ iter 198 214901450657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23877938962 ↔ P 214901450657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 197, value 2. -/
theorem cell13_meet : iter 197 23877938962 = iter 197 214901450657 := by
  decide +kernel
/-- Cell 14 at j = 2530: u = 11427 + 2530*32768 = 82914467, B = 47758733074, arrivals 161/199. -/
theorem cell14_arrivals :
    iter 161 47758733074 = 1 ∧ iter 199 429828597665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47758733074 ↔ P 429828597665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 47758733074 = iter 198 429828597665 := by
  decide +kernel
/-- Cell 16 at j = 2530: u = 27811 + 2530*131072 = 331639971, B = 191024623378, arrivals 117/117. -/
theorem cell16_arrivals :
    iter 117 191024623378 = 1 ∧ iter 117 1719221610401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191024623378 ↔ P 1719221610401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 425458352. -/
theorem cell16_meet : iter 31 191024623378 = iter 31 1719221610401 := by
  decide +kernel
/-- Cell 17 at j = 2530: u = 224419 + 2530*262144 = 663448739, B = 382146473746, arrivals 156/164. -/
theorem cell17_arrivals :
    iter 156 382146473746 = 1 ∧ iter 164 3439318263713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382146473746 ↔ P 3439318263713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 382146473746 = iter 163 3439318263713 := by
  decide +kernel
/-- Cell 18 at j = 2530: u = 93347 + 2530*524288 = 1326541987, B = 764088184594, arrivals 119/279. -/
theorem cell18_arrivals :
    iter 119 764088184594 = 1 ∧ iter 279 6876793661345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764088184594 ↔ P 6876793661345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 278, value 2. -/
theorem cell18_meet : iter 278 764088184594 = iter 278 6876793661345 := by
  decide +kernel
/-- Cell 28 at j = 2530: u = 409824419 + 2530*452984832 = 1146461449379, B = 660361794842386, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 660361794842386 = 1 ∧ iter 238 5943256153581473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660361794842386 ↔ P 5943256153581473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 147244725551. -/
theorem cell28_meet : iter 47 660361794842386 = iter 47 5943256153581473 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2530: [0, 1, 2, 5, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2914642 ≠ iter k 26231777 ∧
    iter k 5829778 ≠ iter k 52468001 ∧
    iter k 11662354 ≠ iter k 104961185 ∧
    iter k 93267730 ≠ iter k 839409569 ∧
    iter k 1492643602 ≠ iter k 13433792417 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ2530

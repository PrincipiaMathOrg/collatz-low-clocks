set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2030.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2030, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2030 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2030.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2030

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










/-- Cell 0 at j = 2030: u = 0 + 2030*2 = 4060, B = 2338642, arrivals 191/191. -/
theorem cell0_arrivals :
    iter 191 2338642 = 1 ∧ iter 191 21047777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2338642 ↔ P 21047777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 333359. -/
theorem cell0_meet : iter 25 2338642 = iter 25 21047777 := by
  decide +kernel
/-- Cell 1 at j = 2030: u = 1 + 2030*4 = 8121, B = 4677778, arrivals 108/100. -/
theorem cell1_arrivals :
    iter 108 4677778 = 1 ∧ iter 100 42100001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4677778 ↔ P 42100001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 107, value 2. -/
theorem cell1_meet : iter 107 4677778 = iter 107 42100001 := by
  decide +kernel
/-- Cell 2 at j = 2030: u = 7 + 2030*8 = 16247, B = 9358354, arrivals 166/90. -/
theorem cell2_arrivals :
    iter 166 9358354 = 1 ∧ iter 90 84225185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9358354 ↔ P 84225185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 165, value 2. -/
theorem cell2_meet : iter 165 9358354 = iter 165 84225185 := by
  decide +kernel
/-- Cell 3 at j = 2030: u = 11 + 2030*16 = 32491, B = 18714898, arrivals 159/159. -/
theorem cell3_arrivals :
    iter 159 18714898 = 1 ∧ iter 159 168434081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18714898 ↔ P 168434081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 2250863. -/
theorem cell3_meet : iter 30 18714898 = iter 30 168434081 := by
  decide +kernel
/-- Cell 4 at j = 2030: u = 19 + 2030*32 = 64979, B = 37427986, arrivals 92/92. -/
theorem cell4_arrivals :
    iter 92 37427986 = 1 ∧ iter 92 336851873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37427986 ↔ P 336851873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 150221. -/
theorem cell4_meet : iter 46 37427986 = iter 46 336851873 := by
  decide +kernel
/-- Cell 5 at j = 2030: u = 3 + 2030*64 = 129923, B = 74835730, arrivals 131/131. -/
theorem cell5_arrivals :
    iter 131 74835730 = 1 ∧ iter 131 673521569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74835730 ↔ P 673521569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 2250146. -/
theorem cell5_meet : iter 32 74835730 = iter 32 673521569 := by
  decide +kernel
/-- Cell 6 at j = 2030: u = 99 + 2030*128 = 259939, B = 149724946, arrivals 132/94. -/
theorem cell6_arrivals :
    iter 132 149724946 = 1 ∧ iter 94 1347524513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149724946 ↔ P 1347524513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 131, value 2. -/
theorem cell6_meet : iter 131 149724946 = iter 131 1347524513 := by
  decide +kernel
/-- Cell 7 at j = 2030: u = 35 + 2030*256 = 519715, B = 299355922, arrivals 133/152. -/
theorem cell7_arrivals :
    iter 133 299355922 = 1 ∧ iter 152 2694203297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299355922 ↔ P 2694203297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 299355922 ≠ iter k 2694203297 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2030: u = 419 + 2030*512 = 1039779, B = 598912786, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 598912786 = 1 ∧ iter 96 5390215073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598912786 ↔ P 5390215073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 67453769. -/
theorem cell8_meet : iter 19 598912786 = iter 19 5390215073 := by
  decide +kernel
/-- Cell 9 at j = 2030: u = 675 + 2030*1024 = 2079395, B = 1197731602, arrivals 154/97. -/
theorem cell9_arrivals :
    iter 154 1197731602 = 1 ∧ iter 97 10779584417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1197731602 ↔ P 10779584417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1197731602 ≠ iter k 10779584417 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2030: u = 163 + 2030*2048 = 4157603, B = 2394779410, arrivals 128/112. -/
theorem cell10_arrivals :
    iter 128 2394779410 = 1 ∧ iter 112 21553014689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2394779410 ↔ P 21553014689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 2. -/
theorem cell10_meet : iter 127 2394779410 = iter 127 21553014689 := by
  decide +kernel
/-- Cell 11 at j = 2030: u = 1187 + 2030*4096 = 8316067, B = 4790054674, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 4790054674 = 1 ∧ iter 118 43110492065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4790054674 ↔ P 43110492065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 83, value 18065. -/
theorem cell11_meet : iter 83 4790054674 = iter 83 43110492065 := by
  decide +kernel
/-- Cell 12 at j = 2030: u = 7331 + 2030*8192 = 16637091, B = 9582964498, arrivals 130/138. -/
theorem cell12_arrivals :
    iter 130 9582964498 = 1 ∧ iter 138 86246680481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9582964498 ↔ P 86246680481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 2. -/
theorem cell12_meet : iter 137 9582964498 = iter 137 86246680481 := by
  decide +kernel
/-- Cell 13 at j = 2030: u = 3235 + 2030*16384 = 33262755, B = 19159346962, arrivals 185/185. -/
theorem cell13_arrivals :
    iter 185 19159346962 = 1 ∧ iter 185 172434122657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19159346962 ↔ P 172434122657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 76897289. -/
theorem cell13_meet : iter 46 19159346962 = iter 46 172434122657 := by
  decide +kernel
/-- Cell 14 at j = 2030: u = 11427 + 2030*32768 = 66530467, B = 38321549074, arrivals 132/297. -/
theorem cell14_arrivals :
    iter 132 38321549074 = 1 ∧ iter 297 344893941665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38321549074 ↔ P 344893941665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38321549074 ≠ iter k 344893941665 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2030: u = 27811 + 2030*131072 = 266103971, B = 153275887378, arrivals 207/153. -/
theorem cell16_arrivals :
    iter 207 153275887378 = 1 ∧ iter 153 1379482986401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153275887378 ↔ P 1379482986401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 206, value 2. -/
theorem cell16_meet : iter 206 153275887378 = iter 206 1379482986401 := by
  decide +kernel
/-- Cell 17 at j = 2030: u = 224419 + 2030*262144 = 532376739, B = 306649001746, arrivals 135/311. -/
theorem cell17_arrivals :
    iter 135 306649001746 = 1 ∧ iter 311 2759841015713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306649001746 ↔ P 2759841015713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 310, value 2. -/
theorem cell17_meet : iter 310 306649001746 = iter 310 2759841015713 := by
  decide +kernel
/-- Cell 18 at j = 2030: u = 93347 + 2030*524288 = 1064397987, B = 613093240594, arrivals 163/190. -/
theorem cell18_arrivals :
    iter 163 613093240594 = 1 ∧ iter 190 5517839165345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613093240594 ↔ P 5517839165345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 613093240594 ≠ iter k 5517839165345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2030: u = 409824419 + 2030*452984832 = 919969033379, B = 529902163226386, arrivals 317/309. -/
theorem cell28_arrivals :
    iter 317 529902163226386 = 1 ∧ iter 309 4769119469037473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529902163226386 ↔ P 4769119469037473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 316, value 2. -/
theorem cell28_meet : iter 316 529902163226386 = iter 316 4769119469037473 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2030: [7, 9, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 299355922 ≠ iter k 2694203297 ∧
    iter k 1197731602 ≠ iter k 10779584417 ∧
    iter k 38321549074 ≠ iter k 344893941665 ∧
    iter k 613093240594 ≠ iter k 5517839165345 :=
  ⟨cell7_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2030

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 113.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 113, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 113 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 113.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ113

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










/-- Cell 0 at j = 113: u = 0 + 113*2 = 226, B = 130258, arrivals 71/71. -/
theorem cell0_arrivals :
    iter 71 130258 = 1 ∧ iter 71 1172321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130258 ↔ P 1172321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 54, value 497. -/
theorem cell0_meet : iter 54 130258 = iter 54 1172321 := by
  decide +kernel
/-- Cell 1 at j = 113: u = 1 + 113*4 = 453, B = 261010, arrivals 88/53. -/
theorem cell1_arrivals :
    iter 88 261010 = 1 ∧ iter 53 2349089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261010 ↔ P 2349089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 261010 ≠ iter k 2349089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 113: u = 7 + 113*8 = 911, B = 524818, arrivals 100/100. -/
theorem cell2_arrivals :
    iter 100 524818 = 1 ∧ iter 100 4723361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524818 ↔ P 4723361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 33, value 23672. -/
theorem cell2_meet : iter 33 524818 = iter 33 4723361 := by
  decide +kernel
/-- Cell 3 at j = 113: u = 11 + 113*16 = 1819, B = 1047826, arrivals 52/101. -/
theorem cell3_arrivals :
    iter 52 1047826 = 1 ∧ iter 101 9430433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047826 ↔ P 9430433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1047826 ≠ iter k 9430433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 113: u = 19 + 113*32 = 3635, B = 2093842, arrivals 156/72. -/
theorem cell4_arrivals :
    iter 156 2093842 = 1 ∧ iter 72 18844577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2093842 ↔ P 18844577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 2093842 = iter 155 18844577 := by
  decide +kernel
/-- Cell 5 at j = 113: u = 3 + 113*64 = 7235, B = 4167442, arrivals 168/149. -/
theorem cell5_arrivals :
    iter 168 4167442 = 1 ∧ iter 149 37506977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4167442 ↔ P 37506977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 4167442 ≠ iter k 37506977 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 113: u = 99 + 113*128 = 14563, B = 8388370, arrivals 112/150. -/
theorem cell6_arrivals :
    iter 112 8388370 = 1 ∧ iter 150 75495329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8388370 ↔ P 75495329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 8388370 = iter 149 75495329 := by
  decide +kernel
/-- Cell 7 at j = 113: u = 35 + 113*256 = 28963, B = 16682770, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 16682770 = 1 ∧ iter 94 150144929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16682770 ↔ P 150144929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 2505242. -/
theorem cell7_meet : iter 17 16682770 = iter 17 150144929 := by
  decide +kernel
/-- Cell 8 at j = 113: u = 419 + 113*512 = 58275, B = 33566482, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 33566482 = 1 ∧ iter 114 302098337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33566482 ↔ P 302098337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 2835371. -/
theorem cell8_meet : iter 21 33566482 = iter 21 302098337 := by
  decide +kernel
/-- Cell 9 at j = 113: u = 675 + 113*1024 = 116387, B = 67038994, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 67038994 = 1 ∧ iter 134 603350945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67038994 ↔ P 603350945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 2831402. -/
theorem cell9_meet : iter 22 67038994 = iter 22 603350945 := by
  decide +kernel
/-- Cell 10 at j = 113: u = 163 + 113*2048 = 231587, B = 133394194, arrivals 143/181. -/
theorem cell10_arrivals :
    iter 143 133394194 = 1 ∧ iter 181 1200547745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133394194 ↔ P 1200547745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 133394194 = iter 180 1200547745 := by
  decide +kernel
/-- Cell 11 at j = 113: u = 1187 + 113*4096 = 464035, B = 267284242, arrivals 128/98. -/
theorem cell11_arrivals :
    iter 128 267284242 = 1 ∧ iter 98 2405558177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267284242 ↔ P 2405558177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 2. -/
theorem cell11_meet : iter 127 267284242 = iter 127 2405558177 := by
  decide +kernel
/-- Cell 12 at j = 113: u = 7331 + 113*8192 = 933027, B = 537423634, arrivals 110/202. -/
theorem cell12_arrivals :
    iter 110 537423634 = 1 ∧ iter 202 4836812705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537423634 ↔ P 4836812705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 537423634 = iter 201 4836812705 := by
  decide +kernel
/-- Cell 13 at j = 113: u = 3235 + 113*16384 = 1854627, B = 1068265234, arrivals 165/165. -/
theorem cell13_arrivals :
    iter 165 1068265234 = 1 ∧ iter 165 9614387105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068265234 ↔ P 9614387105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 93, value 8606. -/
theorem cell13_meet : iter 93 1068265234 = iter 93 9614387105 := by
  decide +kernel
/-- Cell 14 at j = 113: u = 11427 + 113*32768 = 3714211, B = 2139385618, arrivals 196/204. -/
theorem cell14_arrivals :
    iter 196 2139385618 = 1 ∧ iter 204 19254470561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2139385618 ↔ P 19254470561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 2139385618 = iter 203 19254470561 := by
  decide +kernel
/-- Cell 16 at j = 113: u = 27811 + 113*131072 = 14838947, B = 8547233554, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 8547233554 = 1 ∧ iter 149 76925101985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8547233554 ↔ P 76925101985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 2007785. -/
theorem cell16_meet : iter 39 8547233554 = iter 39 76925101985 := by
  decide +kernel
/-- Cell 17 at j = 113: u = 224419 + 113*262144 = 29846691, B = 17191694098, arrivals 104/104. -/
theorem cell17_arrivals :
    iter 104 17191694098 = 1 ∧ iter 104 154725246881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17191694098 ↔ P 154725246881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 79, value 1424. -/
theorem cell17_meet : iter 79 17191694098 = iter 79 154725246881 := by
  decide +kernel
/-- Cell 18 at j = 113: u = 93347 + 113*524288 = 59337891, B = 34178625298, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 34178625298 = 1 ∧ iter 200 307607627681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34178625298 ↔ P 307607627681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 74, value 814745. -/
theorem cell18_meet : iter 74 34178625298 = iter 74 307607627681 := by
  decide +kernel
/-- Cell 28 at j = 113: u = 409824419 + 113*452984832 = 51597110435, B = 29719935610642, arrivals 137/137. -/
theorem cell28_arrivals :
    iter 137 29719935610642 = 1 ∧ iter 137 267479420495777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29719935610642 ↔ P 267479420495777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 4654232822. -/
theorem cell28_meet : iter 38 29719935610642 = iter 38 267479420495777 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 113: [1, 3, 5]. -/
theorem never_meet_cells (k : Nat) :
    iter k 261010 ≠ iter k 2349089 ∧
    iter k 1047826 ≠ iter k 9430433 ∧
    iter k 4167442 ≠ iter k 37506977 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k⟩

end GuardedOutstandingJ113

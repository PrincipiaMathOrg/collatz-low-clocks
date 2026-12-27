set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2738.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2738, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2738 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2738.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2738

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










/-- Cell 0 at j = 2738: u = 0 + 2738*2 = 5476, B = 3154258, arrivals 71/101. -/
theorem cell0_arrivals :
    iter 71 3154258 = 1 ∧ iter 101 28388321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3154258 ↔ P 28388321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 3154258 = iter 100 28388321 := by
  decide +kernel
/-- Cell 1 at j = 2738: u = 1 + 2738*4 = 10953, B = 6309010, arrivals 110/64. -/
theorem cell1_arrivals :
    iter 110 6309010 = 1 ∧ iter 64 56781089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6309010 ↔ P 56781089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6309010 = iter 109 56781089 := by
  decide +kernel
/-- Cell 2 at j = 2738: u = 7 + 2738*8 = 21911, B = 12620818, arrivals 119/103. -/
theorem cell2_arrivals :
    iter 119 12620818 = 1 ∧ iter 103 113587361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12620818 ↔ P 113587361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 12620818 = iter 118 113587361 := by
  decide +kernel
/-- Cell 3 at j = 2738: u = 11 + 2738*16 = 43819, B = 25239826, arrivals 120/120. -/
theorem cell3_arrivals :
    iter 120 25239826 = 1 ∧ iter 120 227158433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25239826 ↔ P 227158433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 960491. -/
theorem cell3_meet : iter 38 25239826 = iter 38 227158433 := by
  decide +kernel
/-- Cell 4 at j = 2738: u = 19 + 2738*32 = 87635, B = 50477842, arrivals 121/189. -/
theorem cell4_arrivals :
    iter 121 50477842 = 1 ∧ iter 189 454300577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50477842 ↔ P 454300577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 50477842 = iter 188 454300577 := by
  decide +kernel
/-- Cell 5 at j = 2738: u = 3 + 2738*64 = 175235, B = 100935442, arrivals 190/190. -/
theorem cell5_arrivals :
    iter 190 100935442 = 1 ∧ iter 190 908418977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100935442 ↔ P 908418977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 5121407. -/
theorem cell5_meet : iter 36 100935442 = iter 36 908418977 := by
  decide +kernel
/-- Cell 6 at j = 2738: u = 99 + 2738*128 = 350563, B = 201924370, arrivals 191/191. -/
theorem cell6_arrivals :
    iter 191 201924370 = 1 ∧ iter 191 1817319329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201924370 ↔ P 1817319329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 32380904. -/
theorem cell6_meet : iter 28 201924370 = iter 28 1817319329 := by
  decide +kernel
/-- Cell 7 at j = 2738: u = 35 + 2738*256 = 700963, B = 403754770, arrivals 154/97. -/
theorem cell7_arrivals :
    iter 154 403754770 = 1 ∧ iter 97 3633792929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403754770 ↔ P 3633792929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 403754770 ≠ iter k 3633792929 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2738: u = 419 + 2738*512 = 1402275, B = 807710482, arrivals 79/79. -/
theorem cell8_arrivals :
    iter 79 807710482 = 1 ∧ iter 79 7269394337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807710482 ↔ P 7269394337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 136455050. -/
theorem cell8_meet : iter 20 807710482 = iter 20 7269394337 := by
  decide +kernel
/-- Cell 9 at j = 2738: u = 675 + 2738*1024 = 2804387, B = 1615326994, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1615326994 = 1 ∧ iter 126 14537942945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1615326994 ↔ P 14537942945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 79, value 3611. -/
theorem cell9_meet : iter 79 1615326994 = iter 79 14537942945 := by
  decide +kernel
/-- Cell 10 at j = 2738: u = 163 + 2738*2048 = 5607587, B = 3229970194, arrivals 111/195. -/
theorem cell10_arrivals :
    iter 111 3229970194 = 1 ∧ iter 195 29069731745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3229970194 ↔ P 29069731745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 3229970194 = iter 194 29069731745 := by
  decide +kernel
/-- Cell 11 at j = 2738: u = 1187 + 2738*4096 = 11216035, B = 6460436242, arrivals 128/269. -/
theorem cell11_arrivals :
    iter 128 6460436242 = 1 ∧ iter 269 58143926177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6460436242 ↔ P 58143926177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6460436242 ≠ iter k 58143926177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2738: u = 7331 + 2738*8192 = 22437027, B = 12923727634, arrivals 167/113. -/
theorem cell12_arrivals :
    iter 167 12923727634 = 1 ∧ iter 113 116313548705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12923727634 ↔ P 116313548705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 12923727634 = iter 166 116313548705 := by
  decide +kernel
/-- Cell 13 at j = 2738: u = 3235 + 2738*16384 = 44862627, B = 25840873234, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 25840873234 = 1 ∧ iter 187 232567859105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25840873234 ↔ P 232567859105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 87, value 1480052. -/
theorem cell13_meet : iter 87 25840873234 = iter 87 232567859105 := by
  decide +kernel
/-- Cell 14 at j = 2738: u = 11427 + 2738*32768 = 89730211, B = 51684601618, arrivals 188/180. -/
theorem cell14_arrivals :
    iter 188 51684601618 = 1 ∧ iter 180 465161414561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51684601618 ↔ P 465161414561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 51684601618 = iter 187 465161414561 := by
  decide +kernel
/-- Cell 16 at j = 2738: u = 27811 + 2738*131072 = 358902947, B = 206728097554, arrivals 117/117. -/
theorem cell16_arrivals :
    iter 117 206728097554 = 1 ∧ iter 117 1860552877985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206728097554 ↔ P 1860552877985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 512750. -/
theorem cell16_meet : iter 63 206728097554 = iter 63 1860552877985 := by
  decide +kernel
/-- Cell 17 at j = 2738: u = 224419 + 2738*262144 = 717974691, B = 413553422098, arrivals 102/202. -/
theorem cell17_arrivals :
    iter 102 413553422098 = 1 ∧ iter 202 3721980798881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413553422098 ↔ P 3721980798881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 413553422098 = iter 201 3721980798881 := by
  decide +kernel
/-- Cell 18 at j = 2738: u = 93347 + 2738*524288 = 1435593891, B = 826902081298, arrivals 135/203. -/
theorem cell18_arrivals :
    iter 135 826902081298 = 1 ∧ iter 203 7442118731681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826902081298 ↔ P 7442118731681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 826902081298 = iter 202 7442118731681 := by
  decide +kernel
/-- Cell 28 at j = 2738: u = 409824419 + 2738*452984832 = 1240682294435, B = 714633001594642, arrivals 292/216. -/
theorem cell28_arrivals :
    iter 292 714633001594642 = 1 ∧ iter 216 6431697014351777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714633001594642 ↔ P 6431697014351777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 291, value 2. -/
theorem cell28_meet : iter 291 714633001594642 = iter 291 6431697014351777 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2738: [7, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 403754770 ≠ iter k 3633792929 ∧
    iter k 6460436242 ≠ iter k 58143926177 :=
  ⟨cell7_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2738

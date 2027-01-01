set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2927.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2927, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2927 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2927.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2927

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










/-- Cell 0 at j = 2927: u = 0 + 2927*2 = 5854, B = 3371986, arrivals 74/144. -/
theorem cell0_arrivals :
    iter 74 3371986 = 1 ∧ iter 144 30347873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3371986 ↔ P 30347873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3371986 = iter 143 30347873 := by
  decide +kernel
/-- Cell 1 at j = 2927: u = 1 + 2927*4 = 11709, B = 6744466, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 6744466 = 1 ∧ iter 75 60700193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6744466 ↔ P 60700193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 47, value 1505. -/
theorem cell1_meet : iter 47 6744466 = iter 47 60700193 := by
  decide +kernel
/-- Cell 2 at j = 2927: u = 7 + 2927*8 = 23423, B = 13491730, arrivals 81/138. -/
theorem cell2_arrivals :
    iter 81 13491730 = 1 ∧ iter 138 121425569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13491730 ↔ P 121425569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13491730 ≠ iter k 121425569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2927: u = 11 + 2927*16 = 46843, B = 26981650, arrivals 77/139. -/
theorem cell3_arrivals :
    iter 77 26981650 = 1 ∧ iter 139 242834849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26981650 ↔ P 242834849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 26981650 = iter 138 242834849 := by
  decide +kernel
/-- Cell 4 at j = 2927: u = 19 + 2927*32 = 93683, B = 53961490, arrivals 121/148. -/
theorem cell4_arrivals :
    iter 121 53961490 = 1 ∧ iter 148 485653409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53961490 ↔ P 485653409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53961490 ≠ iter k 485653409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2927: u = 3 + 2927*64 = 187331, B = 107902738, arrivals 95/141. -/
theorem cell5_arrivals :
    iter 95 107902738 = 1 ∧ iter 141 971124641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107902738 ↔ P 971124641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 107902738 = iter 140 971124641 := by
  decide +kernel
/-- Cell 6 at j = 2927: u = 99 + 2927*128 = 374755, B = 215858962, arrivals 196/115. -/
theorem cell6_arrivals :
    iter 196 215858962 = 1 ∧ iter 115 1942730657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215858962 ↔ P 1942730657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 215858962 ≠ iter k 1942730657 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2927: u = 35 + 2927*256 = 749347, B = 431623954, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 431623954 = 1 ∧ iter 151 3884615585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431623954 ↔ P 3884615585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 97225049. -/
theorem cell7_meet : iter 18 431623954 = iter 18 3884615585 := by
  decide +kernel
/-- Cell 8 at j = 2927: u = 419 + 2927*512 = 1499043, B = 863448850, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 863448850 = 1 ∧ iter 98 7771039649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863448850 ↔ P 7771039649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 6160904. -/
theorem cell8_meet : iter 42 863448850 = iter 42 7771039649 := by
  decide +kernel
/-- Cell 9 at j = 2927: u = 675 + 2927*1024 = 2997923, B = 1726803730, arrivals 134/145. -/
theorem cell9_arrivals :
    iter 134 1726803730 = 1 ∧ iter 145 15541233569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1726803730 ↔ P 15541233569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1726803730 ≠ iter k 15541233569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2927: u = 163 + 2927*2048 = 5994659, B = 3452923666, arrivals 84/184. -/
theorem cell10_arrivals :
    iter 84 3452923666 = 1 ∧ iter 184 31076312993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3452923666 ↔ P 31076312993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 3452923666 = iter 183 31076312993 := by
  decide +kernel
/-- Cell 11 at j = 2927: u = 1187 + 2927*4096 = 11990179, B = 6906343186, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 6906343186 = 1 ∧ iter 101 62157088673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6906343186 ↔ P 62157088673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 5768291. -/
theorem cell11_meet : iter 34 6906343186 = iter 34 62157088673 := by
  decide +kernel
/-- Cell 12 at j = 2927: u = 7331 + 2927*8192 = 23985315, B = 13815541522, arrivals 91/137. -/
theorem cell12_arrivals :
    iter 91 13815541522 = 1 ∧ iter 137 124339873697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13815541522 ↔ P 124339873697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 136, value 2. -/
theorem cell12_meet : iter 136 13815541522 = iter 136 124339873697 := by
  decide +kernel
/-- Cell 13 at j = 2927: u = 3235 + 2927*16384 = 47959203, B = 27624501010, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 27624501010 = 1 ∧ iter 157 248620509089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27624501010 ↔ P 248620509089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 12978245. -/
theorem cell13_meet : iter 38 27624501010 = iter 38 248620509089 := by
  decide +kernel
/-- Cell 14 at j = 2927: u = 11427 + 2927*32768 = 95923363, B = 55251857170, arrivals 139/215. -/
theorem cell14_arrivals :
    iter 139 55251857170 = 1 ∧ iter 215 497266714529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55251857170 ↔ P 497266714529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 55251857170 = iter 214 497266714529 := by
  decide +kernel
/-- Cell 16 at j = 2927: u = 27811 + 2927*131072 = 383675555, B = 220997119762, arrivals 152/263. -/
theorem cell16_arrivals :
    iter 152 220997119762 = 1 ∧ iter 263 1988974077857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220997119762 ↔ P 1988974077857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 220997119762 ≠ iter k 1988974077857 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2927: u = 224419 + 2927*262144 = 767519907, B = 442091466514, arrivals 107/107. -/
theorem cell17_arrivals :
    iter 107 442091466514 = 1 ∧ iter 107 3978823198625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442091466514 ↔ P 3978823198625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 41, value 25962329. -/
theorem cell17_meet : iter 41 442091466514 = iter 41 3978823198625 := by
  decide +kernel
/-- Cell 18 at j = 2927: u = 93347 + 2927*524288 = 1534684323, B = 883978170130, arrivals 154/265. -/
theorem cell18_arrivals :
    iter 154 883978170130 = 1 ∧ iter 265 7955803531169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883978170130 ↔ P 7955803531169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 883978170130 ≠ iter k 7955803531169 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2927: u = 409824419 + 2927*452984832 = 1326296427683, B = 763946742345490, arrivals 316/316. -/
theorem cell28_arrivals :
    iter 316 763946742345490 = 1 ∧ iter 316 6875520681109409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763946742345490 ↔ P 6875520681109409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 151414814378. -/
theorem cell28_meet : iter 44 763946742345490 = iter 44 6875520681109409 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2927: [2, 4, 6, 9, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13491730 ≠ iter k 121425569 ∧
    iter k 53961490 ≠ iter k 485653409 ∧
    iter k 215858962 ≠ iter k 1942730657 ∧
    iter k 1726803730 ≠ iter k 15541233569 ∧
    iter k 220997119762 ≠ iter k 1988974077857 ∧
    iter k 883978170130 ≠ iter k 7955803531169 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2927

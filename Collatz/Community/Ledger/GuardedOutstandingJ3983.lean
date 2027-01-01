set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3983.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3983, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3983 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3983.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3983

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










/-- Cell 0 at j = 3983: u = 0 + 3983*2 = 7966, B = 4588498, arrivals 89/92. -/
theorem cell0_arrivals :
    iter 89 4588498 = 1 ∧ iter 92 41296481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4588498 ↔ P 41296481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4588498 ≠ iter k 41296481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3983: u = 1 + 3983*4 = 15933, B = 9177490, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 9177490 = 1 ∧ iter 74 82597409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9177490 ↔ P 82597409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 51, value 1154. -/
theorem cell1_meet : iter 51 9177490 = iter 51 82597409 := by
  decide +kernel
/-- Cell 2 at j = 3983: u = 7 + 3983*8 = 31871, B = 18357778, arrivals 129/213. -/
theorem cell2_arrivals :
    iter 129 18357778 = 1 ∧ iter 213 165220001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18357778 ↔ P 165220001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 18357778 = iter 212 165220001 := by
  decide +kernel
/-- Cell 3 at j = 3983: u = 11 + 3983*16 = 63739, B = 36713746, arrivals 141/84. -/
theorem cell3_arrivals :
    iter 141 36713746 = 1 ∧ iter 84 330423713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36713746 ↔ P 330423713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36713746 ≠ iter k 330423713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3983: u = 19 + 3983*32 = 127475, B = 73425682, arrivals 93/131. -/
theorem cell4_arrivals :
    iter 93 73425682 = 1 ∧ iter 131 660831137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73425682 ↔ P 660831137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 73425682 = iter 130 660831137 := by
  decide +kernel
/-- Cell 5 at j = 3983: u = 3 + 3983*64 = 254915, B = 146831122, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 146831122 = 1 ∧ iter 97 1321480097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146831122 ↔ P 1321480097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 735815. -/
theorem cell5_meet : iter 33 146831122 = iter 33 1321480097 := by
  decide +kernel
/-- Cell 6 at j = 3983: u = 99 + 3983*128 = 509923, B = 293715730, arrivals 144/152. -/
theorem cell6_arrivals :
    iter 144 293715730 = 1 ∧ iter 152 2643441569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293715730 ↔ P 2643441569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 293715730 = iter 151 2643441569 := by
  decide +kernel
/-- Cell 7 at j = 3983: u = 35 + 3983*256 = 1019683, B = 587337490, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 587337490 = 1 ∧ iter 99 5286037409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587337490 ↔ P 5286037409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 132300155. -/
theorem cell7_meet : iter 18 587337490 = iter 18 5286037409 := by
  decide +kernel
/-- Cell 8 at j = 3983: u = 419 + 3983*512 = 2039715, B = 1174875922, arrivals 135/146. -/
theorem cell8_arrivals :
    iter 135 1174875922 = 1 ∧ iter 146 10573883297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1174875922 ↔ P 10573883297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1174875922 ≠ iter k 10573883297 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3983: u = 675 + 3983*1024 = 4079267, B = 2349657874, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2349657874 = 1 ∧ iter 136 21146920865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2349657874 ↔ P 21146920865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 59610107. -/
theorem cell9_meet : iter 37 2349657874 = iter 37 21146920865 := by
  decide +kernel
/-- Cell 10 at j = 3983: u = 163 + 3983*2048 = 8157347, B = 4698631954, arrivals 102/213. -/
theorem cell10_arrivals :
    iter 102 4698631954 = 1 ∧ iter 213 42287687585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4698631954 ↔ P 42287687585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4698631954 ≠ iter k 42287687585 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3983: u = 1187 + 3983*4096 = 16315555, B = 9397759762, arrivals 103/92. -/
theorem cell11_arrivals :
    iter 103 9397759762 = 1 ∧ iter 92 84579837857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9397759762 ↔ P 84579837857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9397759762 ≠ iter k 84579837857 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3983: u = 7331 + 3983*8192 = 32636067, B = 18798374674, arrivals 139/158. -/
theorem cell12_arrivals :
    iter 139 18798374674 = 1 ∧ iter 158 169185372065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18798374674 ↔ P 169185372065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18798374674 ≠ iter k 169185372065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3983: u = 3235 + 3983*16384 = 65260707, B = 37590167314, arrivals 140/140. -/
theorem cell13_arrivals :
    iter 140 37590167314 = 1 ∧ iter 140 338311505825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37590167314 ↔ P 338311505825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 125, value 38. -/
theorem cell13_meet : iter 125 37590167314 = iter 125 338311505825 := by
  decide +kernel
/-- Cell 14 at j = 3983: u = 11427 + 3983*32768 = 130526371, B = 75183189778, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 75183189778 = 1 ∧ iter 141 676648708001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75183189778 ↔ P 676648708001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 126, value 38. -/
theorem cell14_meet : iter 126 75183189778 = iter 126 676648708001 := by
  decide +kernel
/-- Cell 16 at j = 3983: u = 27811 + 3983*131072 = 522087587, B = 300722450194, arrivals 97/108. -/
theorem cell16_arrivals :
    iter 97 300722450194 = 1 ∧ iter 108 2706502051745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300722450194 ↔ P 2706502051745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 300722450194 ≠ iter k 2706502051745 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3983: u = 224419 + 3983*262144 = 1044343971, B = 601542127378, arrivals 144/201. -/
theorem cell17_arrivals :
    iter 144 601542127378 = 1 ∧ iter 201 5413879146401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601542127378 ↔ P 5413879146401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 601542127378 ≠ iter k 5413879146401 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3983: u = 93347 + 3983*524288 = 2088332451, B = 1202879491858, arrivals 110/248. -/
theorem cell18_arrivals :
    iter 110 1202879491858 = 1 ∧ iter 248 10825915426721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202879491858 ↔ P 10825915426721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1202879491858 = iter 247 10825915426721 := by
  decide +kernel
/-- Cell 28 at j = 3983: u = 409824419 + 3983*452984832 = 1804648410275, B = 1039477484318482, arrivals 207/234. -/
theorem cell28_arrivals :
    iter 207 1039477484318482 = 1 ∧ iter 234 9355297358866337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039477484318482 ↔ P 9355297358866337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1039477484318482 ≠ iter k 9355297358866337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3983: [0, 3, 8, 10, 11, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4588498 ≠ iter k 41296481 ∧
    iter k 36713746 ≠ iter k 330423713 ∧
    iter k 1174875922 ≠ iter k 10573883297 ∧
    iter k 4698631954 ≠ iter k 42287687585 ∧
    iter k 9397759762 ≠ iter k 84579837857 ∧
    iter k 18798374674 ≠ iter k 169185372065 ∧
    iter k 300722450194 ≠ iter k 2706502051745 ∧
    iter k 601542127378 ≠ iter k 5413879146401 ∧
    iter k 1039477484318482 ≠ iter k 9355297358866337 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3983

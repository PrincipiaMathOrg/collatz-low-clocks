set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2212.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2212, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2212 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2212.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2212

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










/-- Cell 0 at j = 2212: u = 0 + 2212*2 = 4424, B = 2548306, arrivals 96/72. -/
theorem cell0_arrivals :
    iter 96 2548306 = 1 ∧ iter 72 22934753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2548306 ↔ P 22934753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 2548306 = iter 95 22934753 := by
  decide +kernel
/-- Cell 1 at j = 2212: u = 1 + 2212*4 = 8849, B = 5097106, arrivals 62/62. -/
theorem cell1_arrivals :
    iter 62 5097106 = 1 ∧ iter 62 45873953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5097106 ↔ P 45873953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 4790. -/
theorem cell1_meet : iter 37 5097106 = iter 37 45873953 := by
  decide +kernel
/-- Cell 2 at j = 2212: u = 7 + 2212*8 = 17703, B = 10197010, arrivals 117/136. -/
theorem cell2_arrivals :
    iter 117 10197010 = 1 ∧ iter 136 91773089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10197010 ↔ P 91773089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10197010 ≠ iter k 91773089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2212: u = 11 + 2212*16 = 35403, B = 20392210, arrivals 99/164. -/
theorem cell3_arrivals :
    iter 99 20392210 = 1 ∧ iter 164 183529889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20392210 ↔ P 183529889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20392210 ≠ iter k 183529889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2212: u = 19 + 2212*32 = 70803, B = 40782610, arrivals 89/89. -/
theorem cell4_arrivals :
    iter 89 40782610 = 1 ∧ iter 89 367043489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40782610 ↔ P 367043489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 2296613. -/
theorem cell4_meet : iter 20 40782610 = iter 20 367043489 := by
  decide +kernel
/-- Cell 5 at j = 2212: u = 3 + 2212*64 = 141571, B = 81544978, arrivals 147/77. -/
theorem cell5_arrivals :
    iter 147 81544978 = 1 ∧ iter 77 733904801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81544978 ↔ P 733904801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 81544978 = iter 146 733904801 := by
  decide +kernel
/-- Cell 6 at j = 2212: u = 99 + 2212*128 = 283235, B = 163143442, arrivals 94/94. -/
theorem cell6_arrivals :
    iter 94 163143442 = 1 ∧ iter 94 1468290977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163143442 ↔ P 1468290977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 8633. -/
theorem cell6_meet : iter 57 163143442 = iter 57 1468290977 := by
  decide +kernel
/-- Cell 7 at j = 2212: u = 35 + 2212*256 = 566307, B = 326192914, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 326192914 = 1 ∧ iter 149 2935736225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326192914 ↔ P 2935736225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32656124. -/
theorem cell7_meet : iter 16 326192914 = iter 16 2935736225 := by
  decide +kernel
/-- Cell 8 at j = 2212: u = 419 + 2212*512 = 1132963, B = 652586770, arrivals 115/96. -/
theorem cell8_arrivals :
    iter 115 652586770 = 1 ∧ iter 96 5873280929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652586770 ↔ P 5873280929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 652586770 ≠ iter k 5873280929 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2212: u = 675 + 2212*1024 = 2265763, B = 1305079570, arrivals 235/132. -/
theorem cell9_arrivals :
    iter 235 1305079570 = 1 ∧ iter 132 11745716129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1305079570 ↔ P 11745716129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1305079570 ≠ iter k 11745716129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2212: u = 163 + 2212*2048 = 4530339, B = 2609475346, arrivals 106/179. -/
theorem cell10_arrivals :
    iter 106 2609475346 = 1 ∧ iter 179 23485278113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2609475346 ↔ P 23485278113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2609475346 ≠ iter k 23485278113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2212: u = 1187 + 2212*4096 = 9061539, B = 5219446546, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 5219446546 = 1 ∧ iter 145 46975018913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5219446546 ↔ P 46975018913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 82666514. -/
theorem cell11_meet : iter 25 5219446546 = iter 25 46975018913 := by
  decide +kernel
/-- Cell 12 at j = 2212: u = 7331 + 2212*8192 = 18128035, B = 10441748242, arrivals 119/119. -/
theorem cell12_arrivals :
    iter 119 10441748242 = 1 ∧ iter 119 93975734177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10441748242 ↔ P 93975734177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 88, value 99677. -/
theorem cell12_meet : iter 88 10441748242 = iter 88 93975734177 := by
  decide +kernel
/-- Cell 13 at j = 2212: u = 3235 + 2212*16384 = 36244643, B = 20876914450, arrivals 155/193. -/
theorem cell13_arrivals :
    iter 155 20876914450 = 1 ∧ iter 193 187892230049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20876914450 ↔ P 187892230049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 20876914450 = iter 192 187892230049 := by
  decide +kernel
/-- Cell 14 at j = 2212: u = 11427 + 2212*32768 = 72494243, B = 41756684050, arrivals 121/137. -/
theorem cell14_arrivals :
    iter 121 41756684050 = 1 ∧ iter 137 375810156449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41756684050 ↔ P 375810156449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 136, value 2. -/
theorem cell14_meet : iter 136 41756684050 = iter 136 375810156449 := by
  decide +kernel
/-- Cell 16 at j = 2212: u = 27811 + 2212*131072 = 289959075, B = 167016427282, arrivals 272/177. -/
theorem cell16_arrivals :
    iter 272 167016427282 = 1 ∧ iter 177 1503147845537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167016427282 ↔ P 1503147845537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 167016427282 ≠ iter k 1503147845537 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2212: u = 224419 + 2212*262144 = 580086947, B = 334130081554, arrivals 216/262. -/
theorem cell17_arrivals :
    iter 216 334130081554 = 1 ∧ iter 262 3007170733985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334130081554 ↔ P 3007170733985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 261, value 2. -/
theorem cell17_meet : iter 261 334130081554 = iter 261 3007170733985 := by
  decide +kernel
/-- Cell 18 at j = 2212: u = 93347 + 2212*524288 = 1159818403, B = 668055400210, arrivals 160/236. -/
theorem cell18_arrivals :
    iter 160 668055400210 = 1 ∧ iter 236 6012498601889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668055400210 ↔ P 6012498601889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 235, value 2. -/
theorem cell18_meet : iter 235 668055400210 = iter 235 6012498601889 := by
  decide +kernel
/-- Cell 28 at j = 2212: u = 409824419 + 2212*452984832 = 1002412272803, B = 577389469134610, arrivals 249/130. -/
theorem cell28_arrivals :
    iter 249 577389469134610 = 1 ∧ iter 130 5196505222211489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577389469134610 ↔ P 5196505222211489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 577389469134610 ≠ iter k 5196505222211489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2212: [2, 3, 8, 9, 10, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10197010 ≠ iter k 91773089 ∧
    iter k 20392210 ≠ iter k 183529889 ∧
    iter k 652586770 ≠ iter k 5873280929 ∧
    iter k 1305079570 ≠ iter k 11745716129 ∧
    iter k 2609475346 ≠ iter k 23485278113 ∧
    iter k 167016427282 ≠ iter k 1503147845537 ∧
    iter k 577389469134610 ≠ iter k 5196505222211489 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2212

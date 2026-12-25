set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2483.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2483, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2483 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2483.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2483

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










/-- Cell 0 at j = 2483: u = 0 + 2483*2 = 4966, B = 2860498, arrivals 158/158. -/
theorem cell0_arrivals :
    iter 158 2860498 = 1 ∧ iter 158 25744481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2860498 ↔ P 25744481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 56, value 8174. -/
theorem cell0_meet : iter 56 2860498 = iter 56 25744481 := by
  decide +kernel
/-- Cell 1 at j = 2483: u = 1 + 2483*4 = 9933, B = 5721490, arrivals 56/102. -/
theorem cell1_arrivals :
    iter 56 5721490 = 1 ∧ iter 102 51493409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5721490 ↔ P 51493409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 101, value 2. -/
theorem cell1_meet : iter 101 5721490 = iter 101 51493409 := by
  decide +kernel
/-- Cell 2 at j = 2483: u = 7 + 2483*8 = 19871, B = 11445778, arrivals 103/206. -/
theorem cell2_arrivals :
    iter 103 11445778 = 1 ∧ iter 206 103012001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11445778 ↔ P 103012001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11445778 ≠ iter k 103012001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2483: u = 11 + 2483*16 = 39739, B = 22889746, arrivals 153/145. -/
theorem cell3_arrivals :
    iter 153 22889746 = 1 ∧ iter 145 206007713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22889746 ↔ P 206007713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 22889746 = iter 152 206007713 := by
  decide +kernel
/-- Cell 4 at j = 2483: u = 19 + 2483*32 = 79475, B = 45777682, arrivals 146/208. -/
theorem cell4_arrivals :
    iter 146 45777682 = 1 ∧ iter 208 411999137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45777682 ↔ P 411999137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 207, value 2. -/
theorem cell4_meet : iter 207 45777682 = iter 207 411999137 := by
  decide +kernel
/-- Cell 5 at j = 2483: u = 3 + 2483*64 = 158915, B = 91535122, arrivals 163/174. -/
theorem cell5_arrivals :
    iter 163 91535122 = 1 ∧ iter 174 823816097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91535122 ↔ P 823816097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 91535122 ≠ iter k 823816097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2483: u = 99 + 2483*128 = 317923, B = 183123730, arrivals 145/126. -/
theorem cell6_arrivals :
    iter 145 183123730 = 1 ∧ iter 126 1648113569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183123730 ↔ P 1648113569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 183123730 ≠ iter k 1648113569 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2483: u = 35 + 2483*256 = 635683, B = 366153490, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 366153490 = 1 ∧ iter 165 3295381409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366153490 ↔ P 3295381409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 123716342. -/
theorem cell7_meet : iter 19 366153490 = iter 19 3295381409 := by
  decide +kernel
/-- Cell 8 at j = 2483: u = 419 + 2483*512 = 1271715, B = 732507922, arrivals 147/158. -/
theorem cell8_arrivals :
    iter 147 732507922 = 1 ∧ iter 158 6592571297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732507922 ↔ P 6592571297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 732507922 ≠ iter k 6592571297 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2483: u = 675 + 2483*1024 = 2543267, B = 1464921874, arrivals 121/129. -/
theorem cell9_arrivals :
    iter 121 1464921874 = 1 ∧ iter 129 13184296865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1464921874 ↔ P 13184296865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 128, value 2. -/
theorem cell9_meet : iter 128 1464921874 = iter 128 13184296865 := by
  decide +kernel
/-- Cell 10 at j = 2483: u = 163 + 2483*2048 = 5085347, B = 2929159954, arrivals 168/130. -/
theorem cell10_arrivals :
    iter 168 2929159954 = 1 ∧ iter 130 26362439585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2929159954 ↔ P 26362439585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 2929159954 = iter 167 26362439585 := by
  decide +kernel
/-- Cell 11 at j = 2483: u = 1187 + 2483*4096 = 10171555, B = 5858815762, arrivals 169/150. -/
theorem cell11_arrivals :
    iter 169 5858815762 = 1 ∧ iter 150 52729341857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5858815762 ↔ P 52729341857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5858815762 ≠ iter k 52729341857 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2483: u = 7331 + 2483*8192 = 20348067, B = 11720486674, arrivals 113/151. -/
theorem cell12_arrivals :
    iter 113 11720486674 = 1 ∧ iter 151 105484380065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11720486674 ↔ P 105484380065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 11720486674 = iter 150 105484380065 := by
  decide +kernel
/-- Cell 13 at j = 2483: u = 3235 + 2483*16384 = 40684707, B = 23434391314, arrivals 255/182. -/
theorem cell13_arrivals :
    iter 255 23434391314 = 1 ∧ iter 182 210909521825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23434391314 ↔ P 210909521825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23434391314 ≠ iter k 210909521825 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2483: u = 11427 + 2483*32768 = 81374371, B = 46871637778, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 46871637778 = 1 ∧ iter 164 421844740001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46871637778 ↔ P 421844740001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 59, value 50222612. -/
theorem cell14_meet : iter 59 46871637778 = iter 59 421844740001 := by
  decide +kernel
/-- Cell 16 at j = 2483: u = 27811 + 2483*131072 = 325479587, B = 187476242194, arrivals 193/193. -/
theorem cell16_arrivals :
    iter 193 187476242194 = 1 ∧ iter 193 1687286179745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187476242194 ↔ P 1687286179745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 2818497890. -/
theorem cell16_meet : iter 33 187476242194 = iter 33 1687286179745 := by
  decide +kernel
/-- Cell 17 at j = 2483: u = 224419 + 2483*262144 = 651127971, B = 375049711378, arrivals 118/194. -/
theorem cell17_arrivals :
    iter 118 375049711378 = 1 ∧ iter 194 3375447402401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375049711378 ↔ P 3375447402401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 375049711378 = iter 193 3375447402401 := by
  decide +kernel
/-- Cell 18 at j = 2483: u = 93347 + 2483*524288 = 1301900451, B = 749894659858, arrivals 195/233. -/
theorem cell18_arrivals :
    iter 195 749894659858 = 1 ∧ iter 233 6749051938721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749894659858 ↔ P 6749051938721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 749894659858 = iter 232 6749051938721 := by
  decide +kernel
/-- Cell 28 at j = 2483: u = 409824419 + 2483*452984832 = 1125171162275, B = 648098589470482, arrivals 162/200. -/
theorem cell28_arrivals :
    iter 162 648098589470482 = 1 ∧ iter 200 5832887305234337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648098589470482 ↔ P 5832887305234337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 199, value 2. -/
theorem cell28_meet : iter 199 648098589470482 = iter 199 5832887305234337 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2483: [2, 5, 6, 8, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11445778 ≠ iter k 103012001 ∧
    iter k 91535122 ≠ iter k 823816097 ∧
    iter k 183123730 ≠ iter k 1648113569 ∧
    iter k 732507922 ≠ iter k 6592571297 ∧
    iter k 5858815762 ≠ iter k 52729341857 ∧
    iter k 23434391314 ≠ iter k 210909521825 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2483

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4114.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4114, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4114 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4114.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4114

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










/-- Cell 0 at j = 4114: u = 0 + 4114*2 = 8228, B = 4739410, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 4739410 = 1 ∧ iter 84 42654689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4739410 ↔ P 42654689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 66, value 1073. -/
theorem cell0_meet : iter 66 4739410 = iter 66 42654689 := by
  decide +kernel
/-- Cell 1 at j = 4114: u = 1 + 4114*4 = 16457, B = 9479314, arrivals 174/128. -/
theorem cell1_arrivals :
    iter 174 9479314 = 1 ∧ iter 128 85313825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9479314 ↔ P 85313825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 173, value 2. -/
theorem cell1_meet : iter 173 9479314 = iter 173 85313825 := by
  decide +kernel
/-- Cell 2 at j = 4114: u = 7 + 4114*8 = 32919, B = 18961426, arrivals 86/175. -/
theorem cell2_arrivals :
    iter 86 18961426 = 1 ∧ iter 175 170652833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18961426 ↔ P 170652833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18961426 ≠ iter k 170652833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4114: u = 11 + 4114*16 = 65835, B = 37921042, arrivals 122/122. -/
theorem cell3_arrivals :
    iter 122 37921042 = 1 ∧ iter 122 341289377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37921042 ↔ P 341289377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 5405402. -/
theorem cell3_meet : iter 25 37921042 = iter 25 341289377 := by
  decide +kernel
/-- Cell 4 at j = 4114: u = 19 + 4114*32 = 131667, B = 75840274, arrivals 112/177. -/
theorem cell4_arrivals :
    iter 112 75840274 = 1 ∧ iter 177 682562465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75840274 ↔ P 682562465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75840274 ≠ iter k 682562465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4114: u = 3 + 4114*64 = 263299, B = 151660306, arrivals 178/205. -/
theorem cell5_arrivals :
    iter 178 151660306 = 1 ∧ iter 205 1364942753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151660306 ↔ P 1364942753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 151660306 ≠ iter k 1364942753 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4114: u = 99 + 4114*128 = 526691, B = 303374098, arrivals 179/106. -/
theorem cell6_arrivals :
    iter 179 303374098 = 1 ∧ iter 106 2730366881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303374098 ↔ P 2730366881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 303374098 ≠ iter k 2730366881 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4114: u = 35 + 4114*256 = 1053219, B = 606654226, arrivals 142/180. -/
theorem cell7_arrivals :
    iter 142 606654226 = 1 ∧ iter 180 5459888033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606654226 ↔ P 5459888033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 606654226 = iter 179 5459888033 := by
  decide +kernel
/-- Cell 8 at j = 4114: u = 419 + 4114*512 = 2106787, B = 1213509394, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 1213509394 = 1 ∧ iter 92 10921584545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213509394 ↔ P 10921584545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 205010939. -/
theorem cell8_meet : iter 20 1213509394 = iter 20 10921584545 := by
  decide +kernel
/-- Cell 9 at j = 4114: u = 675 + 4114*1024 = 4213411, B = 2426924818, arrivals 128/182. -/
theorem cell9_arrivals :
    iter 128 2426924818 = 1 ∧ iter 182 21842323361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2426924818 ↔ P 21842323361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 2426924818 = iter 181 21842323361 := by
  decide +kernel
/-- Cell 10 at j = 4114: u = 163 + 4114*2048 = 8425635, B = 4853165842, arrivals 94/126. -/
theorem cell10_arrivals :
    iter 94 4853165842 = 1 ∧ iter 126 43678492577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4853165842 ↔ P 43678492577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 125, value 2. -/
theorem cell10_meet : iter 125 4853165842 = iter 125 43678492577 := by
  decide +kernel
/-- Cell 11 at j = 4114: u = 1187 + 4114*4096 = 16852131, B = 9706827538, arrivals 184/179. -/
theorem cell11_arrivals :
    iter 184 9706827538 = 1 ∧ iter 179 87361447841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9706827538 ↔ P 87361447841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9706827538 ≠ iter k 87361447841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4114: u = 7331 + 4114*8192 = 33709219, B = 19416510226, arrivals 185/353. -/
theorem cell12_arrivals :
    iter 185 19416510226 = 1 ∧ iter 353 174748592033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19416510226 ↔ P 174748592033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 352, value 2. -/
theorem cell12_meet : iter 352 19416510226 = iter 352 174748592033 := by
  decide +kernel
/-- Cell 13 at j = 4114: u = 3235 + 4114*16384 = 67407011, B = 38826438418, arrivals 148/159. -/
theorem cell13_arrivals :
    iter 148 38826438418 = 1 ∧ iter 159 349437945761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38826438418 ↔ P 349437945761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38826438418 ≠ iter k 349437945761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4114: u = 11427 + 4114*32768 = 134818979, B = 77655731986, arrivals 98/182. -/
theorem cell14_arrivals :
    iter 98 77655731986 = 1 ∧ iter 182 698901587873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77655731986 ↔ P 698901587873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 77655731986 = iter 181 698901587873 := by
  decide +kernel
/-- Cell 16 at j = 4114: u = 27811 + 4114*131072 = 539258019, B = 310612619026, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 310612619026 = 1 ∧ iter 189 2795513571233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310612619026 ↔ P 2795513571233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 518857454. -/
theorem cell16_meet : iter 33 310612619026 = iter 33 2795513571233 := by
  decide +kernel
/-- Cell 17 at j = 4114: u = 224419 + 4114*262144 = 1078684835, B = 621322465042, arrivals 190/190. -/
theorem cell17_arrivals :
    iter 190 621322465042 = 1 ∧ iter 190 5591902185377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621322465042 ↔ P 5591902185377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 20. -/
theorem cell17_meet : iter 184 621322465042 = iter 184 5591902185377 := by
  decide +kernel
/-- Cell 18 at j = 4114: u = 93347 + 4114*524288 = 2157014179, B = 1242440167186, arrivals 102/186. -/
theorem cell18_arrivals :
    iter 102 1242440167186 = 1 ∧ iter 186 11181961504673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1242440167186 ↔ P 11181961504673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 1242440167186 = iter 185 11181961504673 := by
  decide +kernel
/-- Cell 28 at j = 4114: u = 409824419 + 4114*452984832 = 1863989423267, B = 1073657907801874, arrivals 196/191. -/
theorem cell28_arrivals :
    iter 196 1073657907801874 = 1 ∧ iter 191 9662921170216865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073657907801874 ↔ P 9662921170216865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1073657907801874 ≠ iter k 9662921170216865 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4114: [2, 4, 5, 6, 11, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18961426 ≠ iter k 170652833 ∧
    iter k 75840274 ≠ iter k 682562465 ∧
    iter k 151660306 ≠ iter k 1364942753 ∧
    iter k 303374098 ≠ iter k 2730366881 ∧
    iter k 9706827538 ≠ iter k 87361447841 ∧
    iter k 38826438418 ≠ iter k 349437945761 ∧
    iter k 1073657907801874 ≠ iter k 9662921170216865 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4114

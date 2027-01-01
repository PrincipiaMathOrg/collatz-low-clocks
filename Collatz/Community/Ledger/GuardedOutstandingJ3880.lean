set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3880.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3880, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3880 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3880.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3880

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










/-- Cell 0 at j = 3880: u = 0 + 3880*2 = 7760, B = 4469842, arrivals 62/119. -/
theorem cell0_arrivals :
    iter 62 4469842 = 1 ∧ iter 119 40228577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4469842 ↔ P 40228577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4469842 ≠ iter k 40228577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3880: u = 1 + 3880*4 = 15521, B = 8940178, arrivals 120/158. -/
theorem cell1_arrivals :
    iter 120 8940178 = 1 ∧ iter 158 80461601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8940178 ↔ P 80461601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 8940178 = iter 157 80461601 := by
  decide +kernel
/-- Cell 2 at j = 3880: u = 7 + 3880*8 = 31047, B = 17883154, arrivals 94/83. -/
theorem cell2_arrivals :
    iter 94 17883154 = 1 ∧ iter 83 160948385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17883154 ↔ P 160948385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17883154 ≠ iter k 160948385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3880: u = 11 + 3880*16 = 62091, B = 35764498, arrivals 141/122. -/
theorem cell3_arrivals :
    iter 141 35764498 = 1 ∧ iter 122 321880481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35764498 ↔ P 321880481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35764498 ≠ iter k 321880481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3880: u = 19 + 3880*32 = 124179, B = 71527186, arrivals 226/142. -/
theorem cell4_arrivals :
    iter 226 71527186 = 1 ∧ iter 142 643744673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71527186 ↔ P 643744673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 225, value 2. -/
theorem cell4_meet : iter 225 71527186 = iter 225 643744673 := by
  decide +kernel
/-- Cell 5 at j = 3880: u = 3 + 3880*64 = 248323, B = 143034130, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 143034130 = 1 ∧ iter 151 1287307169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143034130 ↔ P 1287307169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 17202881. -/
theorem cell5_meet : iter 30 143034130 = iter 30 1287307169 := by
  decide +kernel
/-- Cell 6 at j = 3880: u = 99 + 3880*128 = 496739, B = 286121746, arrivals 68/117. -/
theorem cell6_arrivals :
    iter 68 286121746 = 1 ∧ iter 117 2575095713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286121746 ↔ P 2575095713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 286121746 ≠ iter k 2575095713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3880: u = 35 + 3880*256 = 993315, B = 572149522, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 572149522 = 1 ∧ iter 88 5149345697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572149522 ↔ P 5149345697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57279557. -/
theorem cell7_meet : iter 16 572149522 = iter 16 5149345697 := by
  decide +kernel
/-- Cell 8 at j = 3880: u = 419 + 3880*512 = 1986979, B = 1144499986, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 1144499986 = 1 ∧ iter 92 10300499873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1144499986 ↔ P 10300499873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 85934423. -/
theorem cell8_meet : iter 18 1144499986 = iter 18 10300499873 := by
  decide +kernel
/-- Cell 9 at j = 3880: u = 675 + 3880*1024 = 3973795, B = 2288906002, arrivals 174/174. -/
theorem cell9_arrivals :
    iter 174 2288906002 = 1 ∧ iter 174 20600154017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2288906002 ↔ P 20600154017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 108756290. -/
theorem cell9_meet : iter 25 2288906002 = iter 25 20600154017 := by
  decide +kernel
/-- Cell 10 at j = 3880: u = 163 + 3880*2048 = 7946403, B = 4577128210, arrivals 167/129. -/
theorem cell10_arrivals :
    iter 167 4577128210 = 1 ∧ iter 129 41194153889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4577128210 ↔ P 41194153889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4577128210 = iter 166 41194153889 := by
  decide +kernel
/-- Cell 11 at j = 3880: u = 1187 + 3880*4096 = 15893667, B = 9154752274, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 9154752274 = 1 ∧ iter 130 82392770465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9154752274 ↔ P 82392770465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 36248645. -/
theorem cell11_meet : iter 27 9154752274 = iter 27 82392770465 := by
  decide +kernel
/-- Cell 12 at j = 3880: u = 7331 + 3880*8192 = 31792291, B = 18312359698, arrivals 96/93. -/
theorem cell12_arrivals :
    iter 96 18312359698 = 1 ∧ iter 93 164811237281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18312359698 ↔ P 164811237281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18312359698 ≠ iter k 164811237281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3880: u = 3235 + 3880*16384 = 63573155, B = 36618137362, arrivals 170/159. -/
theorem cell13_arrivals :
    iter 170 36618137362 = 1 ∧ iter 159 329563236257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36618137362 ↔ P 329563236257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36618137362 ≠ iter k 329563236257 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3880: u = 11427 + 3880*32768 = 127151267, B = 73239129874, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 73239129874 = 1 ∧ iter 133 659152168865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73239129874 ↔ P 659152168865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 60, value 13079198. -/
theorem cell14_meet : iter 60 73239129874 = iter 60 659152168865 := by
  decide +kernel
/-- Cell 16 at j = 3880: u = 27811 + 3880*131072 = 508587171, B = 292946210578, arrivals 162/265. -/
theorem cell16_arrivals :
    iter 162 292946210578 = 1 ∧ iter 265 2636515895201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292946210578 ↔ P 2636515895201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 292946210578 ≠ iter k 2636515895201 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3880: u = 224419 + 3880*262144 = 1017343139, B = 585989648146, arrivals 128/220. -/
theorem cell17_arrivals :
    iter 128 585989648146 = 1 ∧ iter 220 5273906833313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585989648146 ↔ P 5273906833313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 585989648146 = iter 219 5273906833313 := by
  decide +kernel
/-- Cell 18 at j = 3880: u = 93347 + 3880*524288 = 2034330787, B = 1171774533394, arrivals 164/164. -/
theorem cell18_arrivals :
    iter 164 1171774533394 = 1 ∧ iter 164 10545970800545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171774533394 ↔ P 10545970800545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 29030825. -/
theorem cell18_meet : iter 47 1171774533394 = iter 47 10545970800545 := by
  decide +kernel
/-- Cell 28 at j = 3880: u = 409824419 + 3880*452984832 = 1757990972579, B = 1012602800205586, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 1012602800205586 = 1 ∧ iter 169 9113425201850273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012602800205586 ↔ P 9113425201850273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 475730087321. -/
theorem cell28_meet : iter 38 1012602800205586 = iter 38 9113425201850273 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3880: [0, 2, 3, 6, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4469842 ≠ iter k 40228577 ∧
    iter k 17883154 ≠ iter k 160948385 ∧
    iter k 35764498 ≠ iter k 321880481 ∧
    iter k 286121746 ≠ iter k 2575095713 ∧
    iter k 18312359698 ≠ iter k 164811237281 ∧
    iter k 36618137362 ≠ iter k 329563236257 ∧
    iter k 292946210578 ≠ iter k 2636515895201 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3880

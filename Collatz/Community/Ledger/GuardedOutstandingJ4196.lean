set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4196.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4196, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4196 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4196.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4196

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










/-- Cell 0 at j = 4196: u = 0 + 4196*2 = 8392, B = 4833874, arrivals 100/97. -/
theorem cell0_arrivals :
    iter 100 4833874 = 1 ∧ iter 97 43504865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4833874 ↔ P 43504865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4833874 ≠ iter k 43504865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4196: u = 1 + 4196*4 = 16785, B = 9668242, arrivals 52/174. -/
theorem cell1_arrivals :
    iter 52 9668242 = 1 ∧ iter 174 87014177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9668242 ↔ P 87014177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 173, value 2. -/
theorem cell1_meet : iter 173 9668242 = iter 173 87014177 := by
  decide +kernel
/-- Cell 2 at j = 4196: u = 7 + 4196*8 = 33575, B = 19339282, arrivals 156/221. -/
theorem cell2_arrivals :
    iter 156 19339282 = 1 ∧ iter 221 174053537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19339282 ↔ P 174053537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19339282 ≠ iter k 174053537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4196: u = 11 + 4196*16 = 67147, B = 38676754, arrivals 138/157. -/
theorem cell3_arrivals :
    iter 138 38676754 = 1 ∧ iter 157 348090785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38676754 ↔ P 348090785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38676754 ≠ iter k 348090785 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4196: u = 19 + 4196*32 = 134291, B = 77351698, arrivals 139/101. -/
theorem cell4_arrivals :
    iter 139 77351698 = 1 ∧ iter 101 696165281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77351698 ↔ P 696165281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 77351698 = iter 138 696165281 := by
  decide +kernel
/-- Cell 5 at j = 4196: u = 3 + 4196*64 = 268547, B = 154683154, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 154683154 = 1 ∧ iter 159 1392148385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154683154 ↔ P 1392148385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 8268410. -/
theorem cell5_meet : iter 28 154683154 = iter 28 1392148385 := by
  decide +kernel
/-- Cell 6 at j = 4196: u = 99 + 4196*128 = 537187, B = 309419794, arrivals 87/87. -/
theorem cell6_arrivals :
    iter 87 309419794 = 1 ∧ iter 87 2784778145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309419794 ↔ P 2784778145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 1378307. -/
theorem cell6_meet : iter 30 309419794 = iter 30 2784778145 := by
  decide +kernel
/-- Cell 7 at j = 4196: u = 35 + 4196*256 = 1074211, B = 618745618, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 618745618 = 1 ∧ iter 172 5568710561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618745618 ↔ P 5568710561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61944428. -/
theorem cell7_meet : iter 16 618745618 = iter 16 5568710561 := by
  decide +kernel
/-- Cell 8 at j = 4196: u = 419 + 4196*512 = 2148771, B = 1237692178, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 1237692178 = 1 ∧ iter 143 11139229601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237692178 ↔ P 11139229601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 29404181. -/
theorem cell8_meet : iter 26 1237692178 = iter 26 11139229601 := by
  decide +kernel
/-- Cell 9 at j = 4196: u = 675 + 4196*1024 = 4297379, B = 2475290386, arrivals 209/144. -/
theorem cell9_arrivals :
    iter 209 2475290386 = 1 ∧ iter 144 22277613473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2475290386 ↔ P 22277613473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2475290386 ≠ iter k 22277613473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4196: u = 163 + 4196*2048 = 8593571, B = 4949896978, arrivals 88/145. -/
theorem cell10_arrivals :
    iter 88 4949896978 = 1 ∧ iter 145 44549072801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4949896978 ↔ P 44549072801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4949896978 ≠ iter k 44549072801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4196: u = 1187 + 4196*4096 = 17188003, B = 9900289810, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 9900289810 = 1 ∧ iter 111 89102608289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9900289810 ↔ P 89102608289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 41861225. -/
theorem cell11_meet : iter 38 9900289810 = iter 38 89102608289 := by
  decide +kernel
/-- Cell 12 at j = 4196: u = 7331 + 4196*8192 = 34380963, B = 19803434770, arrivals 166/158. -/
theorem cell12_arrivals :
    iter 166 19803434770 = 1 ∧ iter 158 178230912929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19803434770 ↔ P 178230912929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 19803434770 = iter 165 178230912929 := by
  decide +kernel
/-- Cell 13 at j = 4196: u = 3235 + 4196*16384 = 68750499, B = 39600287506, arrivals 175/232. -/
theorem cell13_arrivals :
    iter 175 39600287506 = 1 ∧ iter 232 356402587553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39600287506 ↔ P 356402587553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39600287506 ≠ iter k 356402587553 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4196: u = 11427 + 4196*32768 = 137505955, B = 79203430162, arrivals 149/214. -/
theorem cell14_arrivals :
    iter 149 79203430162 = 1 ∧ iter 214 712830871457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79203430162 ↔ P 712830871457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 79203430162 ≠ iter k 712830871457 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4196: u = 27811 + 4196*131072 = 550005923, B = 316803411730, arrivals 235/319. -/
theorem cell16_arrivals :
    iter 235 316803411730 = 1 ∧ iter 319 2851230705569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316803411730 ↔ P 2851230705569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 318, value 2. -/
theorem cell16_meet : iter 318 316803411730 = iter 318 2851230705569 := by
  decide +kernel
/-- Cell 17 at j = 4196: u = 224419 + 4196*262144 = 1100180643, B = 633704050450, arrivals 117/171. -/
theorem cell17_arrivals :
    iter 117 633704050450 = 1 ∧ iter 171 5703336454049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633704050450 ↔ P 5703336454049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 633704050450 = iter 170 5703336454049 := by
  decide +kernel
/-- Cell 18 at j = 4196: u = 93347 + 4196*524288 = 2200005795, B = 1267203338002, arrivals 294/118. -/
theorem cell18_arrivals :
    iter 294 1267203338002 = 1 ∧ iter 118 11404830042017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1267203338002 ↔ P 11404830042017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 293, value 2. -/
theorem cell18_meet : iter 293 1267203338002 = iter 293 11404830042017 := by
  decide +kernel
/-- Cell 28 at j = 4196: u = 409824419 + 4196*452984832 = 1901134179491, B = 1095053287386898, arrivals 242/215. -/
theorem cell28_arrivals :
    iter 242 1095053287386898 = 1 ∧ iter 215 9855479586482081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095053287386898 ↔ P 9855479586482081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1095053287386898 ≠ iter k 9855479586482081 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 4196: [0, 2, 3, 9, 10, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4833874 ≠ iter k 43504865 ∧
    iter k 19339282 ≠ iter k 174053537 ∧
    iter k 38676754 ≠ iter k 348090785 ∧
    iter k 2475290386 ≠ iter k 22277613473 ∧
    iter k 4949896978 ≠ iter k 44549072801 ∧
    iter k 39600287506 ≠ iter k 356402587553 ∧
    iter k 79203430162 ≠ iter k 712830871457 ∧
    iter k 1095053287386898 ≠ iter k 9855479586482081 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4196

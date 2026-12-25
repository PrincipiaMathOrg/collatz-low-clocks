set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2075.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2075, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2075 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2075.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2075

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










/-- Cell 0 at j = 2075: u = 0 + 2075*2 = 4150, B = 2390482, arrivals 153/172. -/
theorem cell0_arrivals :
    iter 153 2390482 = 1 ∧ iter 172 21514337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2390482 ↔ P 21514337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2390482 ≠ iter k 21514337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2075: u = 1 + 2075*4 = 8301, B = 4781458, arrivals 97/70. -/
theorem cell1_arrivals :
    iter 97 4781458 = 1 ∧ iter 70 43033121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4781458 ↔ P 43033121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4781458 ≠ iter k 43033121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2075: u = 7 + 2075*8 = 16607, B = 9565714, arrivals 128/128. -/
theorem cell2_arrivals :
    iter 128 9565714 = 1 ∧ iter 128 86091425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9565714 ↔ P 86091425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 122, value 20. -/
theorem cell2_meet : iter 122 9565714 = iter 122 86091425 := by
  decide +kernel
/-- Cell 3 at j = 2075: u = 11 + 2075*16 = 33211, B = 19129618, arrivals 156/148. -/
theorem cell3_arrivals :
    iter 156 19129618 = 1 ∧ iter 148 172166561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19129618 ↔ P 172166561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 19129618 = iter 155 172166561 := by
  decide +kernel
/-- Cell 4 at j = 2075: u = 19 + 2075*32 = 66419, B = 38257426, arrivals 130/103. -/
theorem cell4_arrivals :
    iter 130 38257426 = 1 ∧ iter 103 344316833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38257426 ↔ P 344316833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38257426 ≠ iter k 344316833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2075: u = 3 + 2075*64 = 132803, B = 76494610, arrivals 101/158. -/
theorem cell5_arrivals :
    iter 101 76494610 = 1 ∧ iter 158 688451489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76494610 ↔ P 688451489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76494610 ≠ iter k 688451489 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2075: u = 99 + 2075*128 = 265699, B = 153042706, arrivals 300/105. -/
theorem cell6_arrivals :
    iter 300 153042706 = 1 ∧ iter 105 1377384353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153042706 ↔ P 1377384353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 153042706 ≠ iter k 1377384353 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2075: u = 35 + 2075*256 = 531235, B = 305991442, arrivals 179/179. -/
theorem cell7_arrivals :
    iter 179 305991442 = 1 ∧ iter 179 2753922977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305991442 ↔ P 2753922977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 523405415. -/
theorem cell7_meet : iter 23 305991442 = iter 23 2753922977 := by
  decide +kernel
/-- Cell 8 at j = 2075: u = 419 + 2075*512 = 1062819, B = 612183826, arrivals 77/161. -/
theorem cell8_arrivals :
    iter 77 612183826 = 1 ∧ iter 161 5509654433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612183826 ↔ P 5509654433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 160, value 2. -/
theorem cell8_meet : iter 160 612183826 = iter 160 5509654433 := by
  decide +kernel
/-- Cell 9 at j = 2075: u = 675 + 2075*1024 = 2125475, B = 1224273682, arrivals 162/105. -/
theorem cell9_arrivals :
    iter 162 1224273682 = 1 ∧ iter 105 11018463137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224273682 ↔ P 11018463137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1224273682 ≠ iter k 11018463137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2075: u = 163 + 2075*2048 = 4249763, B = 2447863570, arrivals 79/144. -/
theorem cell10_arrivals :
    iter 79 2447863570 = 1 ∧ iter 144 22030772129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2447863570 ↔ P 22030772129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2447863570 ≠ iter k 22030772129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2075: u = 1187 + 2075*4096 = 8500387, B = 4896222994, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 4896222994 = 1 ∧ iter 145 44066006945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4896222994 ↔ P 44066006945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 220827890. -/
theorem cell11_meet : iter 33 4896222994 = iter 33 44066006945 := by
  decide +kernel
/-- Cell 12 at j = 2075: u = 7331 + 2075*8192 = 17005731, B = 9795301138, arrivals 111/184. -/
theorem cell12_arrivals :
    iter 111 9795301138 = 1 ∧ iter 184 88157710241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9795301138 ↔ P 88157710241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9795301138 ≠ iter k 88157710241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2075: u = 3235 + 2075*16384 = 34000035, B = 19584020242, arrivals 139/250. -/
theorem cell13_arrivals :
    iter 139 19584020242 = 1 ∧ iter 250 176256182177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19584020242 ↔ P 176256182177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19584020242 ≠ iter k 176256182177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2075: u = 11427 + 2075*32768 = 68005027, B = 39170895634, arrivals 167/148. -/
theorem cell14_arrivals :
    iter 167 39170895634 = 1 ∧ iter 148 352538060705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39170895634 ↔ P 352538060705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39170895634 ≠ iter k 352538060705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2075: u = 27811 + 2075*131072 = 272002211, B = 156673273618, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 156673273618 = 1 ∧ iter 131 1410059462561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156673273618 ↔ P 1410059462561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 310177361. -/
theorem cell16_meet : iter 28 156673273618 = iter 28 1410059462561 := by
  decide +kernel
/-- Cell 17 at j = 2075: u = 224419 + 2075*262144 = 544173219, B = 313443774226, arrivals 170/189. -/
theorem cell17_arrivals :
    iter 170 313443774226 = 1 ∧ iter 189 2820993968033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313443774226 ↔ P 2820993968033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 313443774226 ≠ iter k 2820993968033 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2075: u = 93347 + 2075*524288 = 1087990947, B = 626682785554, arrivals 144/190. -/
theorem cell18_arrivals :
    iter 144 626682785554 = 1 ∧ iter 190 5640145069985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626682785554 ↔ P 5640145069985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 626682785554 = iter 189 5640145069985 := by
  decide +kernel
/-- Cell 28 at j = 2075: u = 409824419 + 2075*452984832 = 940353350819, B = 541643530071826, arrivals 298/298. -/
theorem cell28_arrivals :
    iter 298 541643530071826 = 1 ∧ iter 298 4874791770646433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541643530071826 ↔ P 4874791770646433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 133, value 512399. -/
theorem cell28_meet : iter 133 541643530071826 = iter 133 4874791770646433 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2075: [0, 1, 4, 5, 6, 9, 10, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2390482 ≠ iter k 21514337 ∧
    iter k 4781458 ≠ iter k 43033121 ∧
    iter k 38257426 ≠ iter k 344316833 ∧
    iter k 76494610 ≠ iter k 688451489 ∧
    iter k 153042706 ≠ iter k 1377384353 ∧
    iter k 1224273682 ≠ iter k 11018463137 ∧
    iter k 2447863570 ≠ iter k 22030772129 ∧
    iter k 9795301138 ≠ iter k 88157710241 ∧
    iter k 19584020242 ≠ iter k 176256182177 ∧
    iter k 39170895634 ≠ iter k 352538060705 ∧
    iter k 313443774226 ≠ iter k 2820993968033 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2075

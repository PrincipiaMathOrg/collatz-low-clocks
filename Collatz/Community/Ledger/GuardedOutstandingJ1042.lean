set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1042.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1042, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1042 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1042.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1042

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










/-- Cell 0 at j = 1042: u = 0 + 1042*2 = 2084, B = 1200466, arrivals 133/79. -/
theorem cell0_arrivals :
    iter 133 1200466 = 1 ∧ iter 79 10804193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1200466 ↔ P 10804193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 1200466 = iter 132 10804193 := by
  decide +kernel
/-- Cell 1 at j = 1042: u = 1 + 1042*4 = 4169, B = 2401426, arrivals 153/134. -/
theorem cell1_arrivals :
    iter 153 2401426 = 1 ∧ iter 134 21612833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2401426 ↔ P 21612833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2401426 ≠ iter k 21612833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1042: u = 7 + 1042*8 = 8343, B = 4805650, arrivals 154/165. -/
theorem cell2_arrivals :
    iter 154 4805650 = 1 ∧ iter 165 43250849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4805650 ↔ P 43250849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4805650 ≠ iter k 43250849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1042: u = 11 + 1042*16 = 16683, B = 9609490, arrivals 101/136. -/
theorem cell3_arrivals :
    iter 101 9609490 = 1 ∧ iter 136 86485409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9609490 ↔ P 86485409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9609490 ≠ iter k 86485409 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1042: u = 19 + 1042*32 = 33363, B = 19217170, arrivals 156/118. -/
theorem cell4_arrivals :
    iter 156 19217170 = 1 ∧ iter 118 172954529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19217170 ↔ P 172954529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 19217170 = iter 155 172954529 := by
  decide +kernel
/-- Cell 5 at j = 1042: u = 3 + 1042*64 = 66691, B = 38414098, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 38414098 = 1 ∧ iter 100 345726881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38414098 ↔ P 345726881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 59, value 123482. -/
theorem cell5_meet : iter 59 38414098 = iter 59 345726881 := by
  decide +kernel
/-- Cell 6 at j = 1042: u = 99 + 1042*128 = 133475, B = 76881682, arrivals 139/158. -/
theorem cell6_arrivals :
    iter 139 76881682 = 1 ∧ iter 158 691935137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76881682 ↔ P 691935137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 76881682 ≠ iter k 691935137 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1042: u = 35 + 1042*256 = 266787, B = 153669394, arrivals 132/86. -/
theorem cell7_arrivals :
    iter 132 153669394 = 1 ∧ iter 86 1383024545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153669394 ↔ P 1383024545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 131, value 2. -/
theorem cell7_meet : iter 131 153669394 = iter 131 1383024545 := by
  decide +kernel
/-- Cell 8 at j = 1042: u = 419 + 1042*512 = 533923, B = 307539730, arrivals 225/225. -/
theorem cell8_arrivals :
    iter 225 307539730 = 1 ∧ iter 225 2767857569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307539730 ↔ P 2767857569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 51955931. -/
theorem cell8_meet : iter 20 307539730 = iter 20 2767857569 := by
  decide +kernel
/-- Cell 9 at j = 1042: u = 675 + 1042*1024 = 1067683, B = 614985490, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 614985490 = 1 ∧ iter 161 5534869409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614985490 ↔ P 5534869409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 4109168. -/
theorem cell9_meet : iter 31 614985490 = iter 31 5534869409 := by
  decide +kernel
/-- Cell 10 at j = 1042: u = 163 + 1042*2048 = 2134179, B = 1229287186, arrivals 108/181. -/
theorem cell10_arrivals :
    iter 108 1229287186 = 1 ∧ iter 181 11063584673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1229287186 ↔ P 11063584673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1229287186 ≠ iter k 11063584673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1042: u = 1187 + 1042*4096 = 4269219, B = 2459070226, arrivals 158/163. -/
theorem cell11_arrivals :
    iter 158 2459070226 = 1 ∧ iter 163 22131632033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2459070226 ↔ P 22131632033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2459070226 ≠ iter k 22131632033 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1042: u = 7331 + 1042*8192 = 8543395, B = 4920995602, arrivals 75/164. -/
theorem cell12_arrivals :
    iter 75 4920995602 = 1 ∧ iter 164 44288960417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4920995602 ↔ P 44288960417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4920995602 ≠ iter k 44288960417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1042: u = 3235 + 1042*16384 = 17075363, B = 9835409170, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 9835409170 = 1 ∧ iter 127 88518682529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9835409170 ↔ P 88518682529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 5848157. -/
theorem cell13_meet : iter 44 9835409170 = iter 44 88518682529 := by
  decide +kernel
/-- Cell 14 at j = 1042: u = 11427 + 1042*32768 = 34155683, B = 19673673490, arrivals 166/193. -/
theorem cell14_arrivals :
    iter 166 19673673490 = 1 ∧ iter 193 177063061409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19673673490 ↔ P 177063061409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19673673490 ≠ iter k 177063061409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1042: u = 27811 + 1042*131072 = 136604835, B = 78684385042, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 78684385042 = 1 ∧ iter 187 708159465377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78684385042 ↔ P 708159465377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 131436965. -/
theorem cell16_meet : iter 33 78684385042 = iter 33 708159465377 := by
  decide +kernel
/-- Cell 17 at j = 1042: u = 224419 + 1042*262144 = 273378467, B = 157465997074, arrivals 112/169. -/
theorem cell17_arrivals :
    iter 112 157465997074 = 1 ∧ iter 169 1417193973665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157465997074 ↔ P 1417193973665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 157465997074 ≠ iter k 1417193973665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1042: u = 93347 + 1042*524288 = 546401443, B = 314727231250, arrivals 197/197. -/
theorem cell18_arrivals :
    iter 197 314727231250 = 1 ∧ iter 197 2832545081249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314727231250 ↔ P 2832545081249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 44, value 62379173. -/
theorem cell18_meet : iter 44 314727231250 = iter 44 2832545081249 := by
  decide +kernel
/-- Cell 28 at j = 1042: u = 409824419 + 1042*452984832 = 472420019363, B = 272113931153170, arrivals 170/170. -/
theorem cell28_arrivals :
    iter 170 272113931153170 = 1 ∧ iter 170 2449025380378529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272113931153170 ↔ P 2449025380378529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 47940608180. -/
theorem cell28_meet : iter 41 272113931153170 = iter 41 2449025380378529 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1042: [1, 2, 3, 6, 10, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2401426 ≠ iter k 21612833 ∧
    iter k 4805650 ≠ iter k 43250849 ∧
    iter k 9609490 ≠ iter k 86485409 ∧
    iter k 76881682 ≠ iter k 691935137 ∧
    iter k 1229287186 ≠ iter k 11063584673 ∧
    iter k 2459070226 ≠ iter k 22131632033 ∧
    iter k 4920995602 ≠ iter k 44288960417 ∧
    iter k 19673673490 ≠ iter k 177063061409 ∧
    iter k 157465997074 ≠ iter k 1417193973665 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1042

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2580.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2580, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2580 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2580.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2580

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










/-- Cell 0 at j = 2580: u = 0 + 2580*2 = 5160, B = 2972242, arrivals 63/185. -/
theorem cell0_arrivals :
    iter 63 2972242 = 1 ∧ iter 185 26750177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2972242 ↔ P 26750177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 184, value 2. -/
theorem cell0_meet : iter 184 2972242 = iter 184 26750177 := by
  decide +kernel
/-- Cell 1 at j = 2580: u = 1 + 2580*4 = 10321, B = 5944978, arrivals 186/129. -/
theorem cell1_arrivals :
    iter 186 5944978 = 1 ∧ iter 129 53504801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5944978 ↔ P 53504801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5944978 ≠ iter k 53504801 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2580: u = 7 + 2580*8 = 20647, B = 11892754, arrivals 84/84. -/
theorem cell2_arrivals :
    iter 84 11892754 = 1 ∧ iter 84 107034785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11892754 ↔ P 107034785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 30, value 476786. -/
theorem cell2_meet : iter 30 11892754 = iter 30 107034785 := by
  decide +kernel
/-- Cell 3 at j = 2580: u = 11 + 2580*16 = 41291, B = 23783698, arrivals 188/188. -/
theorem cell3_arrivals :
    iter 188 23783698 = 1 ∧ iter 188 214053281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23783698 ↔ P 214053281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 389. -/
theorem cell3_meet : iter 111 23783698 = iter 111 214053281 := by
  decide +kernel
/-- Cell 4 at j = 2580: u = 19 + 2580*32 = 82579, B = 47565586, arrivals 113/189. -/
theorem cell4_arrivals :
    iter 113 47565586 = 1 ∧ iter 189 428090273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47565586 ↔ P 428090273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 47565586 = iter 188 428090273 := by
  decide +kernel
/-- Cell 5 at j = 2580: u = 3 + 2580*64 = 165123, B = 95110930, arrivals 87/152. -/
theorem cell5_arrivals :
    iter 87 95110930 = 1 ∧ iter 152 855998369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95110930 ↔ P 855998369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 95110930 ≠ iter k 855998369 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2580: u = 99 + 2580*128 = 330339, B = 190275346, arrivals 191/172. -/
theorem cell6_arrivals :
    iter 191 190275346 = 1 ∧ iter 172 1712478113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190275346 ↔ P 1712478113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 190275346 ≠ iter k 1712478113 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2580: u = 35 + 2580*256 = 660515, B = 380456722, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 380456722 = 1 ∧ iter 135 3424110497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380456722 ↔ P 3424110497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38088632. -/
theorem cell7_meet : iter 16 380456722 = iter 16 3424110497 := by
  decide +kernel
/-- Cell 8 at j = 2580: u = 419 + 2580*512 = 1321379, B = 761114386, arrivals 90/90. -/
theorem cell8_arrivals :
    iter 90 761114386 = 1 ∧ iter 90 6850029473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761114386 ↔ P 6850029473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 49, value 3436631. -/
theorem cell8_meet : iter 49 761114386 = iter 49 6850029473 := by
  decide +kernel
/-- Cell 9 at j = 2580: u = 675 + 2580*1024 = 2642595, B = 1522134802, arrivals 194/194. -/
theorem cell9_arrivals :
    iter 194 1522134802 = 1 ∧ iter 194 13699213217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1522134802 ↔ P 13699213217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 36161759. -/
theorem cell9_meet : iter 26 1522134802 = iter 26 13699213217 := by
  decide +kernel
/-- Cell 10 at j = 2580: u = 163 + 2580*2048 = 5284003, B = 3043585810, arrivals 149/138. -/
theorem cell10_arrivals :
    iter 149 3043585810 = 1 ∧ iter 138 27392272289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3043585810 ↔ P 27392272289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3043585810 ≠ iter k 27392272289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2580: u = 1187 + 2580*4096 = 10568867, B = 6087667474, arrivals 131/150. -/
theorem cell11_arrivals :
    iter 131 6087667474 = 1 ∧ iter 150 54789007265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6087667474 ↔ P 54789007265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6087667474 ≠ iter k 54789007265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2580: u = 7331 + 2580*8192 = 21142691, B = 12178190098, arrivals 140/197. -/
theorem cell12_arrivals :
    iter 140 12178190098 = 1 ∧ iter 197 109603710881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12178190098 ↔ P 109603710881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12178190098 ≠ iter k 109603710881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2580: u = 3235 + 2580*16384 = 42273955, B = 24349798162, arrivals 179/366. -/
theorem cell13_arrivals :
    iter 179 24349798162 = 1 ∧ iter 366 219148183457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24349798162 ↔ P 219148183457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24349798162 ≠ iter k 219148183457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2580: u = 11427 + 2580*32768 = 84552867, B = 48702451474, arrivals 142/142. -/
theorem cell14_arrivals :
    iter 142 48702451474 = 1 ∧ iter 142 438322063265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48702451474 ↔ P 438322063265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 118, value 692. -/
theorem cell14_meet : iter 118 48702451474 = iter 118 438322063265 := by
  decide +kernel
/-- Cell 16 at j = 2580: u = 27811 + 2580*131072 = 338193571, B = 194799496978, arrivals 228/182. -/
theorem cell16_arrivals :
    iter 228 194799496978 = 1 ∧ iter 182 1753195472801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194799496978 ↔ P 1753195472801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 227, value 2. -/
theorem cell16_meet : iter 227 194799496978 = iter 227 1753195472801 := by
  decide +kernel
/-- Cell 17 at j = 2580: u = 224419 + 2580*262144 = 676555939, B = 389696220946, arrivals 129/202. -/
theorem cell17_arrivals :
    iter 129 389696220946 = 1 ∧ iter 202 3507265988513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389696220946 ↔ P 3507265988513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 389696220946 ≠ iter k 3507265988513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2580: u = 93347 + 2580*524288 = 1352756387, B = 779187678994, arrivals 184/184. -/
theorem cell18_arrivals :
    iter 184 779187678994 = 1 ∧ iter 184 7012689110945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779187678994 ↔ P 7012689110945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 7085. -/
theorem cell18_meet : iter 144 779187678994 = iter 144 7012689110945 := by
  decide +kernel
/-- Cell 28 at j = 2580: u = 409824419 + 2580*452984832 = 1169110690979, B = 673407758003986, arrivals 292/292. -/
theorem cell28_arrivals :
    iter 292 673407758003986 = 1 ∧ iter 292 6060669822035873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673407758003986 ↔ P 6060669822035873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 31529. -/
theorem cell28_meet : iter 215 673407758003986 = iter 215 6060669822035873 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2580: [1, 5, 6, 10, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5944978 ≠ iter k 53504801 ∧
    iter k 95110930 ≠ iter k 855998369 ∧
    iter k 190275346 ≠ iter k 1712478113 ∧
    iter k 3043585810 ≠ iter k 27392272289 ∧
    iter k 6087667474 ≠ iter k 54789007265 ∧
    iter k 12178190098 ≠ iter k 109603710881 ∧
    iter k 24349798162 ≠ iter k 219148183457 ∧
    iter k 389696220946 ≠ iter k 3507265988513 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2580

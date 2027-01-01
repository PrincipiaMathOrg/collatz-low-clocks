set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 589.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 589, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 589 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 589.  For the 14 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ589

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










/-- Cell 0 at j = 589: u = 0 + 589*2 = 1178, B = 678610, arrivals 91/91. -/
theorem cell0_arrivals :
    iter 91 678610 = 1 ∧ iter 91 6107489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678610 ↔ P 6107489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 67, value 692. -/
theorem cell0_meet : iter 67 678610 = iter 67 6107489 := by
  decide +kernel
/-- Cell 1 at j = 589: u = 1 + 589*4 = 2357, B = 1357714, arrivals 92/149. -/
theorem cell1_arrivals :
    iter 92 1357714 = 1 ∧ iter 149 12219425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1357714 ↔ P 12219425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1357714 ≠ iter k 12219425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 589: u = 7 + 589*8 = 4719, B = 2718226, arrivals 77/96. -/
theorem cell2_arrivals :
    iter 77 2718226 = 1 ∧ iter 96 24464033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2718226 ↔ P 24464033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2718226 ≠ iter k 24464033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 589: u = 11 + 589*16 = 9435, B = 5434642, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 5434642 = 1 ∧ iter 151 48911777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5434642 ↔ P 48911777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 145, value 20. -/
theorem cell3_meet : iter 145 5434642 = iter 145 48911777 := by
  decide +kernel
/-- Cell 4 at j = 589: u = 19 + 589*32 = 18867, B = 10867474, arrivals 79/144. -/
theorem cell4_arrivals :
    iter 79 10867474 = 1 ∧ iter 144 97807265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10867474 ↔ P 97807265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10867474 ≠ iter k 97807265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 589: u = 3 + 589*64 = 37699, B = 21714706, arrivals 69/134. -/
theorem cell5_arrivals :
    iter 69 21714706 = 1 ∧ iter 134 195432353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21714706 ↔ P 195432353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 21714706 ≠ iter k 195432353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 589: u = 99 + 589*128 = 75491, B = 43482898, arrivals 100/135. -/
theorem cell6_arrivals :
    iter 100 43482898 = 1 ∧ iter 135 391346081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43482898 ↔ P 391346081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 43482898 ≠ iter k 391346081 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 589: u = 35 + 589*256 = 150819, B = 86871826, arrivals 155/98. -/
theorem cell7_arrivals :
    iter 155 86871826 = 1 ∧ iter 98 781846433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86871826 ↔ P 781846433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 86871826 ≠ iter k 781846433 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 589: u = 419 + 589*512 = 301987, B = 173944594, arrivals 137/102. -/
theorem cell8_arrivals :
    iter 137 173944594 = 1 ∧ iter 102 1565501345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173944594 ↔ P 1565501345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 173944594 ≠ iter k 1565501345 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 589: u = 675 + 589*1024 = 603811, B = 347795218, arrivals 138/203. -/
theorem cell9_arrivals :
    iter 138 347795218 = 1 ∧ iter 203 3130156961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347795218 ↔ P 3130156961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 347795218 ≠ iter k 3130156961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 589: u = 163 + 589*2048 = 1206435, B = 694906642, arrivals 158/101. -/
theorem cell10_arrivals :
    iter 158 694906642 = 1 ∧ iter 101 6254159777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694906642 ↔ P 6254159777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 694906642 ≠ iter k 6254159777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 589: u = 1187 + 589*4096 = 2413731, B = 1390309138, arrivals 121/308. -/
theorem cell11_arrivals :
    iter 121 1390309138 = 1 ∧ iter 308 12512782241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1390309138 ↔ P 12512782241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1390309138 ≠ iter k 12512782241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 589: u = 7331 + 589*8192 = 4832419, B = 2783473426, arrivals 141/168. -/
theorem cell12_arrivals :
    iter 141 2783473426 = 1 ∧ iter 168 25051260833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2783473426 ↔ P 25051260833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2783473426 ≠ iter k 25051260833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 589: u = 3235 + 589*16384 = 9653411, B = 5560364818, arrivals 161/142. -/
theorem cell13_arrivals :
    iter 161 5560364818 = 1 ∧ iter 142 50043283361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5560364818 ↔ P 50043283361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5560364818 ≠ iter k 50043283361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 589: u = 11427 + 589*32768 = 19311779, B = 11123584786, arrivals 154/303. -/
theorem cell14_arrivals :
    iter 154 11123584786 = 1 ∧ iter 303 100112263073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11123584786 ↔ P 100112263073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11123584786 ≠ iter k 100112263073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 589: u = 27811 + 589*131072 = 77229219, B = 44484030226, arrivals 202/202. -/
theorem cell16_arrivals :
    iter 202 44484030226 = 1 ∧ iter 202 400356272033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44484030226 ↔ P 400356272033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 2648018. -/
theorem cell16_meet : iter 60 44484030226 = iter 60 400356272033 := by
  decide +kernel
/-- Cell 17 at j = 589: u = 224419 + 589*262144 = 154627235, B = 89065287442, arrivals 111/173. -/
theorem cell17_arrivals :
    iter 111 89065287442 = 1 ∧ iter 173 801587586977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89065287442 ↔ P 801587586977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 172, value 2. -/
theorem cell17_meet : iter 172 89065287442 = iter 172 801587586977 := by
  decide +kernel
/-- Cell 18 at j = 589: u = 93347 + 589*524288 = 308898979, B = 177925811986, arrivals 166/147. -/
theorem cell18_arrivals :
    iter 166 177925811986 = 1 ∧ iter 147 1601332307873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177925811986 ↔ P 1601332307873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 177925811986 ≠ iter k 1601332307873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 589: u = 409824419 + 589*452984832 = 267217890467, B = 153917504909074, arrivals 255/217. -/
theorem cell28_arrivals :
    iter 255 153917504909074 = 1 ∧ iter 217 1385257544181665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153917504909074 ↔ P 1385257544181665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 254, value 2. -/
theorem cell28_meet : iter 254 153917504909074 = iter 254 1385257544181665 := by
  decide +kernel
/-- The 14 opposite-parity cells at j = 589: [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1357714 ≠ iter k 12219425 ∧
    iter k 2718226 ≠ iter k 24464033 ∧
    iter k 10867474 ≠ iter k 97807265 ∧
    iter k 21714706 ≠ iter k 195432353 ∧
    iter k 43482898 ≠ iter k 391346081 ∧
    iter k 86871826 ≠ iter k 781846433 ∧
    iter k 173944594 ≠ iter k 1565501345 ∧
    iter k 347795218 ≠ iter k 3130156961 ∧
    iter k 694906642 ≠ iter k 6254159777 ∧
    iter k 1390309138 ≠ iter k 12512782241 ∧
    iter k 2783473426 ≠ iter k 25051260833 ∧
    iter k 5560364818 ≠ iter k 50043283361 ∧
    iter k 11123584786 ≠ iter k 100112263073 ∧
    iter k 177925811986 ≠ iter k 1601332307873 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ589

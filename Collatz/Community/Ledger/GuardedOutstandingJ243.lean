set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 243.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 243, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 243 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 243.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ243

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










/-- Cell 0 at j = 243: u = 0 + 243*2 = 486, B = 280018, arrivals 77/77. -/
theorem cell0_arrivals :
    iter 77 280018 = 1 ∧ iter 77 2520161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280018 ↔ P 2520161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 2249. -/
theorem cell0_meet : iter 45 280018 = iter 45 2520161 := by
  decide +kernel
/-- Cell 1 at j = 243: u = 1 + 243*4 = 973, B = 560530, arrivals 135/116. -/
theorem cell1_arrivals :
    iter 135 560530 = 1 ∧ iter 116 5044769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560530 ↔ P 5044769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 560530 ≠ iter k 5044769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 243: u = 7 + 243*8 = 1951, B = 1123858, arrivals 117/74. -/
theorem cell2_arrivals :
    iter 117 1123858 = 1 ∧ iter 74 10114721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1123858 ↔ P 10114721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1123858 ≠ iter k 10114721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 243: u = 11 + 243*16 = 3899, B = 2245906, arrivals 137/75. -/
theorem cell3_arrivals :
    iter 137 2245906 = 1 ∧ iter 75 20213153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2245906 ↔ P 20213153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 136, value 2. -/
theorem cell3_meet : iter 136 2245906 = iter 136 20213153 := by
  decide +kernel
/-- Cell 4 at j = 243: u = 19 + 243*32 = 7795, B = 4490002, arrivals 76/157. -/
theorem cell4_arrivals :
    iter 76 4490002 = 1 ∧ iter 157 40410017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4490002 ↔ P 40410017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4490002 ≠ iter k 40410017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 243: u = 3 + 243*64 = 15555, B = 8959762, arrivals 139/109. -/
theorem cell5_arrivals :
    iter 139 8959762 = 1 ∧ iter 109 80637857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8959762 ↔ P 80637857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 8959762 = iter 138 80637857 := by
  decide +kernel
/-- Cell 6 at j = 243: u = 99 + 243*128 = 31203, B = 17973010, arrivals 110/110. -/
theorem cell6_arrivals :
    iter 110 17973010 = 1 ∧ iter 110 161757089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17973010 ↔ P 161757089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 63, value 32501. -/
theorem cell6_meet : iter 63 17973010 = iter 63 161757089 := by
  decide +kernel
/-- Cell 7 at j = 243: u = 35 + 243*256 = 62243, B = 35852050, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 35852050 = 1 ∧ iter 168 322668449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35852050 ↔ P 322668449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 12113732. -/
theorem cell7_meet : iter 19 35852050 = iter 19 322668449 := by
  decide +kernel
/-- Cell 8 at j = 243: u = 419 + 243*512 = 124835, B = 71905042, arrivals 58/161. -/
theorem cell8_arrivals :
    iter 58 71905042 = 1 ∧ iter 161 647145377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71905042 ↔ P 647145377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 71905042 ≠ iter k 647145377 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 243: u = 675 + 243*1024 = 249507, B = 143716114, arrivals 67/254. -/
theorem cell9_arrivals :
    iter 67 143716114 = 1 ∧ iter 254 1293445025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143716114 ↔ P 1293445025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 143716114 ≠ iter k 1293445025 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 243: u = 163 + 243*2048 = 497827, B = 286748434, arrivals 125/144. -/
theorem cell10_arrivals :
    iter 125 286748434 = 1 ∧ iter 144 2580735905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286748434 ↔ P 2580735905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 286748434 ≠ iter k 2580735905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 243: u = 1187 + 243*4096 = 996515, B = 573992722, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 573992722 = 1 ∧ iter 115 5165934497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573992722 ↔ P 5165934497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 68, value 97301. -/
theorem cell11_meet : iter 68 573992722 = iter 68 5165934497 := by
  decide +kernel
/-- Cell 12 at j = 243: u = 7331 + 243*8192 = 1997987, B = 1150840594, arrivals 84/135. -/
theorem cell12_arrivals :
    iter 84 1150840594 = 1 ∧ iter 135 10357565345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150840594 ↔ P 10357565345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1150840594 ≠ iter k 10357565345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 243: u = 3235 + 243*16384 = 3984547, B = 2295099154, arrivals 201/193. -/
theorem cell13_arrivals :
    iter 201 2295099154 = 1 ∧ iter 193 20655892385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2295099154 ↔ P 20655892385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 2295099154 = iter 200 20655892385 := by
  decide +kernel
/-- Cell 14 at j = 243: u = 11427 + 243*32768 = 7974051, B = 4593053458, arrivals 148/278. -/
theorem cell14_arrivals :
    iter 148 4593053458 = 1 ∧ iter 278 41337481121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4593053458 ↔ P 41337481121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 277, value 2. -/
theorem cell14_meet : iter 277 4593053458 = iter 277 41337481121 := by
  decide +kernel
/-- Cell 16 at j = 243: u = 27811 + 243*131072 = 31878307, B = 18361904914, arrivals 242/93. -/
theorem cell16_arrivals :
    iter 242 18361904914 = 1 ∧ iter 93 165257144225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18361904914 ↔ P 165257144225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 18361904914 ≠ iter k 165257144225 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 243: u = 224419 + 243*262144 = 63925411, B = 36821036818, arrivals 262/300. -/
theorem cell17_arrivals :
    iter 262 36821036818 = 1 ∧ iter 300 331389331361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36821036818 ↔ P 331389331361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 299, value 2. -/
theorem cell17_meet : iter 299 36821036818 = iter 299 331389331361 := by
  decide +kernel
/-- Cell 18 at j = 243: u = 93347 + 243*524288 = 127495331, B = 73437310738, arrivals 95/190. -/
theorem cell18_arrivals :
    iter 95 73437310738 = 1 ∧ iter 190 660935796641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73437310738 ↔ P 660935796641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 73437310738 ≠ iter k 660935796641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 243: u = 409824419 + 243*452984832 = 110485138595, B = 63639439830802, arrivals 165/195. -/
theorem cell28_arrivals :
    iter 165 63639439830802 = 1 ∧ iter 195 572754958477217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63639439830802 ↔ P 572754958477217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 194, value 2. -/
theorem cell28_meet : iter 194 63639439830802 = iter 194 572754958477217 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 243: [1, 2, 4, 8, 9, 10, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 560530 ≠ iter k 5044769 ∧
    iter k 1123858 ≠ iter k 10114721 ∧
    iter k 4490002 ≠ iter k 40410017 ∧
    iter k 71905042 ≠ iter k 647145377 ∧
    iter k 143716114 ≠ iter k 1293445025 ∧
    iter k 286748434 ≠ iter k 2580735905 ∧
    iter k 1150840594 ≠ iter k 10357565345 ∧
    iter k 18361904914 ≠ iter k 165257144225 ∧
    iter k 73437310738 ≠ iter k 660935796641 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ243

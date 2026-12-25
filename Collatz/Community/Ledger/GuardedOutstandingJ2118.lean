set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2118.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2118, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2118 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2118.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2118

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










/-- Cell 0 at j = 2118: u = 0 + 2118*2 = 4236, B = 2440018, arrivals 134/45. -/
theorem cell0_arrivals :
    iter 134 2440018 = 1 ∧ iter 45 21960161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2440018 ↔ P 21960161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2440018 ≠ iter k 21960161 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2118: u = 1 + 2118*4 = 8473, B = 4880530, arrivals 108/108. -/
theorem cell1_arrivals :
    iter 108 4880530 = 1 ∧ iter 108 43924769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4880530 ↔ P 43924769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 3440. -/
theorem cell1_meet : iter 39 4880530 = iter 39 43924769 := by
  decide +kernel
/-- Cell 2 at j = 2118: u = 7 + 2118*8 = 16951, B = 9763858, arrivals 174/220. -/
theorem cell2_arrivals :
    iter 174 9763858 = 1 ∧ iter 220 87874721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9763858 ↔ P 87874721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 219, value 2. -/
theorem cell2_meet : iter 219 9763858 = iter 219 87874721 := by
  decide +kernel
/-- Cell 3 at j = 2118: u = 11 + 2118*16 = 33899, B = 19525906, arrivals 221/221. -/
theorem cell3_arrivals :
    iter 221 19525906 = 1 ∧ iter 221 175733153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19525906 ↔ P 175733153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 1855529. -/
theorem cell3_meet : iter 24 19525906 = iter 24 175733153 := by
  decide +kernel
/-- Cell 4 at j = 2118: u = 19 + 2118*32 = 67795, B = 39050002, arrivals 119/100. -/
theorem cell4_arrivals :
    iter 119 39050002 = 1 ∧ iter 100 351450017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39050002 ↔ P 351450017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39050002 ≠ iter k 351450017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2118: u = 3 + 2118*64 = 135555, B = 78079762, arrivals 139/139. -/
theorem cell5_arrivals :
    iter 139 78079762 = 1 ∧ iter 139 702717857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78079762 ↔ P 702717857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 3297710. -/
theorem cell5_meet : iter 22 78079762 = iter 22 702717857 := by
  decide +kernel
/-- Cell 6 at j = 2118: u = 99 + 2118*128 = 271203, B = 156213010, arrivals 224/140. -/
theorem cell6_arrivals :
    iter 224 156213010 = 1 ∧ iter 140 1405917089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156213010 ↔ P 1405917089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 223, value 2. -/
theorem cell6_meet : iter 223 156213010 = iter 223 1405917089 := by
  decide +kernel
/-- Cell 7 at j = 2118: u = 35 + 2118*256 = 542243, B = 312332050, arrivals 160/149. -/
theorem cell7_arrivals :
    iter 160 312332050 = 1 ∧ iter 149 2810988449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312332050 ↔ P 2810988449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 312332050 ≠ iter k 2810988449 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2118: u = 419 + 2118*512 = 1084835, B = 624865042, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 624865042 = 1 ∧ iter 150 5623785377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624865042 ↔ P 5623785377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 57, value 892721. -/
theorem cell8_meet : iter 57 624865042 = iter 57 5623785377 := by
  decide +kernel
/-- Cell 9 at j = 2118: u = 675 + 2118*1024 = 2169507, B = 1249636114, arrivals 154/170. -/
theorem cell9_arrivals :
    iter 154 1249636114 = 1 ∧ iter 170 11246725025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1249636114 ↔ P 11246725025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 169, value 2. -/
theorem cell9_meet : iter 169 1249636114 = iter 169 11246725025 := by
  decide +kernel
/-- Cell 10 at j = 2118: u = 163 + 2118*2048 = 4337827, B = 2498588434, arrivals 144/163. -/
theorem cell10_arrivals :
    iter 144 2498588434 = 1 ∧ iter 163 22487295905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2498588434 ↔ P 22487295905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2498588434 ≠ iter k 22487295905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2118: u = 1187 + 2118*4096 = 8676515, B = 4997672722, arrivals 145/172. -/
theorem cell11_arrivals :
    iter 145 4997672722 = 1 ∧ iter 172 44979054497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4997672722 ↔ P 44979054497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4997672722 ≠ iter k 44979054497 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2118: u = 7331 + 2118*8192 = 17357987, B = 9998200594, arrivals 146/173. -/
theorem cell12_arrivals :
    iter 146 9998200594 = 1 ∧ iter 173 89983805345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9998200594 ↔ P 89983805345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9998200594 ≠ iter k 89983805345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2118: u = 3235 + 2118*16384 = 34704547, B = 19989819154, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 19989819154 = 1 ∧ iter 174 179908372385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19989819154 ↔ P 179908372385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 60, value 3569825. -/
theorem cell13_meet : iter 60 19989819154 = iter 60 179908372385 := by
  decide +kernel
/-- Cell 14 at j = 2118: u = 11427 + 2118*32768 = 69414051, B = 39982493458, arrivals 232/232. -/
theorem cell14_arrivals :
    iter 232 39982493458 = 1 ∧ iter 232 359842441121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39982493458 ↔ P 359842441121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 53, value 11283212. -/
theorem cell14_meet : iter 53 39982493458 = iter 53 359842441121 := by
  decide +kernel
/-- Cell 16 at j = 2118: u = 27811 + 2118*131072 = 277638307, B = 159919664914, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 159919664914 = 1 ∧ iter 169 1439276984225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159919664914 ↔ P 1439276984225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 200351270. -/
theorem cell16_meet : iter 35 159919664914 = iter 35 1439276984225 := by
  decide +kernel
/-- Cell 17 at j = 2118: u = 224419 + 2118*262144 = 555445411, B = 319936556818, arrivals 216/189. -/
theorem cell17_arrivals :
    iter 216 319936556818 = 1 ∧ iter 189 2879429011361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319936556818 ↔ P 2879429011361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 319936556818 ≠ iter k 2879429011361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2118: u = 93347 + 2118*524288 = 1110535331, B = 639668350738, arrivals 179/179. -/
theorem cell18_arrivals :
    iter 179 639668350738 = 1 ∧ iter 179 5757015156641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639668350738 ↔ P 5757015156641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 57, value 3760769. -/
theorem cell18_meet : iter 57 639668350738 = iter 57 5757015156641 := by
  decide +kernel
/-- Cell 28 at j = 2118: u = 409824419 + 2118*452984832 = 959831698595, B = 552863058390802, arrivals 222/241. -/
theorem cell28_arrivals :
    iter 222 552863058390802 = 1 ∧ iter 241 4975767525517217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552863058390802 ↔ P 4975767525517217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 552863058390802 ≠ iter k 4975767525517217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2118: [0, 4, 7, 10, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2440018 ≠ iter k 21960161 ∧
    iter k 39050002 ≠ iter k 351450017 ∧
    iter k 312332050 ≠ iter k 2810988449 ∧
    iter k 2498588434 ≠ iter k 22487295905 ∧
    iter k 4997672722 ≠ iter k 44979054497 ∧
    iter k 9998200594 ≠ iter k 89983805345 ∧
    iter k 319936556818 ≠ iter k 2879429011361 ∧
    iter k 552863058390802 ≠ iter k 4975767525517217 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2118

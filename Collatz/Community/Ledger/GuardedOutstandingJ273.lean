set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 273.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 273, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 273 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 273.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ273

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










/-- Cell 0 at j = 273: u = 0 + 273*2 = 546, B = 314578, arrivals 93/101. -/
theorem cell0_arrivals :
    iter 93 314578 = 1 ∧ iter 101 2831201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314578 ↔ P 2831201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 314578 = iter 100 2831201 := by
  decide +kernel
/-- Cell 1 at j = 273: u = 1 + 273*4 = 1093, B = 629650, arrivals 102/140. -/
theorem cell1_arrivals :
    iter 102 629650 = 1 ∧ iter 140 5666849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629650 ↔ P 5666849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 629650 = iter 139 5666849 := by
  decide +kernel
/-- Cell 2 at j = 273: u = 7 + 273*8 = 2191, B = 1262098, arrivals 71/87. -/
theorem cell2_arrivals :
    iter 71 1262098 = 1 ∧ iter 87 11358881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1262098 ↔ P 11358881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 86, value 2. -/
theorem cell2_meet : iter 86 1262098 = iter 86 11358881 := by
  decide +kernel
/-- Cell 3 at j = 273: u = 11 + 273*16 = 4379, B = 2522386, arrivals 180/161. -/
theorem cell3_arrivals :
    iter 180 2522386 = 1 ∧ iter 161 22701473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2522386 ↔ P 22701473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2522386 ≠ iter k 22701473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 273: u = 19 + 273*32 = 8755, B = 5042962, arrivals 219/219. -/
theorem cell4_arrivals :
    iter 219 5042962 = 1 ∧ iter 219 45386657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5042962 ↔ P 45386657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 425981. -/
theorem cell4_meet : iter 21 5042962 = iter 21 45386657 := by
  decide +kernel
/-- Cell 5 at j = 273: u = 3 + 273*64 = 17475, B = 10065682, arrivals 79/79. -/
theorem cell5_arrivals :
    iter 79 10065682 = 1 ∧ iter 79 90591137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10065682 ↔ P 90591137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 151328. -/
theorem cell5_meet : iter 33 10065682 = iter 33 90591137 := by
  decide +kernel
/-- Cell 6 at j = 273: u = 99 + 273*128 = 35043, B = 20184850, arrivals 202/91. -/
theorem cell6_arrivals :
    iter 202 20184850 = 1 ∧ iter 91 181663649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20184850 ↔ P 181663649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 20184850 ≠ iter k 181663649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 273: u = 35 + 273*256 = 69923, B = 40275730, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 40275730 = 1 ∧ iter 165 362481569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40275730 ↔ P 362481569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 6048182. -/
theorem cell7_meet : iter 17 40275730 = iter 17 362481569 := by
  decide +kernel
/-- Cell 8 at j = 273: u = 419 + 273*512 = 140195, B = 80752402, arrivals 204/204. -/
theorem cell8_arrivals :
    iter 204 80752402 = 1 ∧ iter 204 726771617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80752402 ↔ P 726771617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 2158265. -/
theorem cell8_meet : iter 29 80752402 = iter 29 726771617 := by
  decide +kernel
/-- Cell 9 at j = 273: u = 675 + 273*1024 = 280227, B = 161410834, arrivals 83/110. -/
theorem cell9_arrivals :
    iter 83 161410834 = 1 ∧ iter 110 1452697505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161410834 ↔ P 1452697505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 161410834 ≠ iter k 1452697505 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 273: u = 163 + 273*2048 = 559267, B = 322137874, arrivals 103/187. -/
theorem cell10_arrivals :
    iter 103 322137874 = 1 ∧ iter 187 2899240865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322137874 ↔ P 2899240865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 322137874 = iter 186 2899240865 := by
  decide +kernel
/-- Cell 11 at j = 273: u = 1187 + 273*4096 = 1119395, B = 644771602, arrivals 142/104. -/
theorem cell11_arrivals :
    iter 142 644771602 = 1 ∧ iter 104 5802944417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644771602 ↔ P 5802944417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 644771602 = iter 141 5802944417 := by
  decide +kernel
/-- Cell 12 at j = 273: u = 7331 + 273*8192 = 2243747, B = 1292398354, arrivals 165/208. -/
theorem cell12_arrivals :
    iter 165 1292398354 = 1 ∧ iter 208 11631585185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1292398354 ↔ P 11631585185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1292398354 ≠ iter k 11631585185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 273: u = 3235 + 273*16384 = 4476067, B = 2578214674, arrivals 144/117. -/
theorem cell13_arrivals :
    iter 144 2578214674 = 1 ∧ iter 117 23203932065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2578214674 ↔ P 23203932065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2578214674 ≠ iter k 23203932065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 273: u = 11427 + 273*32768 = 8957091, B = 5159284498, arrivals 145/118. -/
theorem cell14_arrivals :
    iter 145 5159284498 = 1 ∧ iter 118 46433560481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5159284498 ↔ P 46433560481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5159284498 ≠ iter k 46433560481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 273: u = 27811 + 273*131072 = 35810467, B = 20626829074, arrivals 174/253. -/
theorem cell16_arrivals :
    iter 174 20626829074 = 1 ∧ iter 253 185641461665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20626829074 ↔ P 185641461665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 20626829074 ≠ iter k 185641461665 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 273: u = 224419 + 273*262144 = 71789731, B = 41350885138, arrivals 148/170. -/
theorem cell17_arrivals :
    iter 148 41350885138 = 1 ∧ iter 170 372157966241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41350885138 ↔ P 372157966241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 41350885138 = iter 169 372157966241 := by
  decide +kernel
/-- Cell 18 at j = 273: u = 93347 + 273*524288 = 143223971, B = 82497007378, arrivals 233/157. -/
theorem cell18_arrivals :
    iter 233 82497007378 = 1 ∧ iter 157 742473066401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82497007378 ↔ P 742473066401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 82497007378 = iter 232 742473066401 := by
  decide +kernel
/-- Cell 28 at j = 273: u = 409824419 + 273*452984832 = 124074683555, B = 71467017727762, arrivals 227/173. -/
theorem cell28_arrivals :
    iter 227 71467017727762 = 1 ∧ iter 173 643203159549857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71467017727762 ↔ P 643203159549857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 226, value 2. -/
theorem cell28_meet : iter 226 71467017727762 = iter 226 643203159549857 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 273: [3, 6, 9, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2522386 ≠ iter k 22701473 ∧
    iter k 20184850 ≠ iter k 181663649 ∧
    iter k 161410834 ≠ iter k 1452697505 ∧
    iter k 1292398354 ≠ iter k 11631585185 ∧
    iter k 2578214674 ≠ iter k 23203932065 ∧
    iter k 5159284498 ≠ iter k 46433560481 ∧
    iter k 20626829074 ≠ iter k 185641461665 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ273

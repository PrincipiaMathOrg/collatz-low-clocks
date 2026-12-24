set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2019.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2019, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2019 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2019.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2019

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










/-- Cell 0 at j = 2019: u = 0 + 2019*2 = 4038, B = 2325970, arrivals 126/145. -/
theorem cell0_arrivals :
    iter 126 2325970 = 1 ∧ iter 145 20933729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2325970 ↔ P 20933729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2325970 ≠ iter k 20933729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2019: u = 1 + 2019*4 = 8077, B = 4652434, arrivals 108/108. -/
theorem cell1_arrivals :
    iter 108 4652434 = 1 ∧ iter 108 41871905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4652434 ↔ P 41871905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 50, value 3503. -/
theorem cell1_meet : iter 50 4652434 = iter 50 41871905 := by
  decide +kernel
/-- Cell 2 at j = 2019: u = 7 + 2019*8 = 16159, B = 9307666, arrivals 71/109. -/
theorem cell2_arrivals :
    iter 71 9307666 = 1 ∧ iter 109 83768993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9307666 ↔ P 83768993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 9307666 = iter 108 83768993 := by
  decide +kernel
/-- Cell 3 at j = 2019: u = 11 + 2019*16 = 32315, B = 18613522, arrivals 137/156. -/
theorem cell3_arrivals :
    iter 137 18613522 = 1 ∧ iter 156 167521697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18613522 ↔ P 167521697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18613522 ≠ iter k 167521697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2019: u = 19 + 2019*32 = 64627, B = 37225234, arrivals 149/195. -/
theorem cell4_arrivals :
    iter 149 37225234 = 1 ∧ iter 195 335027105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37225234 ↔ P 335027105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 194, value 2. -/
theorem cell4_meet : iter 194 37225234 = iter 194 335027105 := by
  decide +kernel
/-- Cell 5 at j = 2019: u = 3 + 2019*64 = 129219, B = 74430226, arrivals 169/177. -/
theorem cell5_arrivals :
    iter 169 74430226 = 1 ∧ iter 177 669872033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74430226 ↔ P 669872033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 176, value 2. -/
theorem cell5_meet : iter 176 74430226 = iter 176 669872033 := by
  decide +kernel
/-- Cell 6 at j = 2019: u = 99 + 2019*128 = 258531, B = 148913938, arrivals 140/140. -/
theorem cell6_arrivals :
    iter 140 148913938 = 1 ∧ iter 140 1340225441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148913938 ↔ P 1340225441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 14151152. -/
theorem cell6_meet : iter 24 148913938 = iter 24 1340225441 := by
  decide +kernel
/-- Cell 7 at j = 2019: u = 35 + 2019*256 = 516899, B = 297733906, arrivals 125/179. -/
theorem cell7_arrivals :
    iter 125 297733906 = 1 ∧ iter 179 2679605153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297733906 ↔ P 2679605153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 178, value 2. -/
theorem cell7_meet : iter 178 297733906 = iter 178 2679605153 := by
  decide +kernel
/-- Cell 8 at j = 2019: u = 419 + 2019*512 = 1034147, B = 595668754, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 595668754 = 1 ∧ iter 115 5361018785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595668754 ↔ P 5361018785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 50, value 49808. -/
theorem cell8_meet : iter 50 595668754 = iter 50 5361018785 := by
  decide +kernel
/-- Cell 9 at j = 2019: u = 675 + 2019*1024 = 2068131, B = 1191243538, arrivals 81/219. -/
theorem cell9_arrivals :
    iter 81 1191243538 = 1 ∧ iter 219 10721191841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191243538 ↔ P 10721191841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 218, value 2. -/
theorem cell9_meet : iter 218 1191243538 = iter 218 10721191841 := by
  decide +kernel
/-- Cell 10 at j = 2019: u = 163 + 2019*2048 = 4135075, B = 2381803282, arrivals 201/128. -/
theorem cell10_arrivals :
    iter 201 2381803282 = 1 ∧ iter 128 21436229537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2381803282 ↔ P 21436229537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2381803282 ≠ iter k 21436229537 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2019: u = 1187 + 2019*4096 = 8271011, B = 4764102418, arrivals 118/83. -/
theorem cell11_arrivals :
    iter 118 4764102418 = 1 ∧ iter 83 42876921761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4764102418 ↔ P 42876921761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4764102418 ≠ iter k 42876921761 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2019: u = 7331 + 2019*8192 = 16546979, B = 9531059986, arrivals 222/222. -/
theorem cell12_arrivals :
    iter 222 9531059986 = 1 ∧ iter 222 85779539873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9531059986 ↔ P 85779539873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 153014123. -/
theorem cell12_meet : iter 44 9531059986 = iter 44 85779539873 := by
  decide +kernel
/-- Cell 13 at j = 2019: u = 3235 + 2019*16384 = 33082531, B = 19055537938, arrivals 177/131. -/
theorem cell13_arrivals :
    iter 177 19055537938 = 1 ∧ iter 131 171499841441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19055537938 ↔ P 171499841441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 176, value 2. -/
theorem cell13_meet : iter 176 19055537938 = iter 176 171499841441 := by
  decide +kernel
/-- Cell 14 at j = 2019: u = 11427 + 2019*32768 = 66170019, B = 38113931026, arrivals 121/121. -/
theorem cell14_arrivals :
    iter 121 38113931026 = 1 ∧ iter 121 343025379233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38113931026 ↔ P 343025379233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 98, value 119. -/
theorem cell14_meet : iter 98 38113931026 = iter 98 343025379233 := by
  decide +kernel
/-- Cell 16 at j = 2019: u = 27811 + 2019*131072 = 264662179, B = 152445415186, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 152445415186 = 1 ∧ iter 150 1372008736673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152445415186 ↔ P 1372008736673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 452710748. -/
theorem cell16_meet : iter 29 152445415186 = iter 29 1372008736673 := by
  decide +kernel
/-- Cell 17 at j = 2019: u = 224419 + 2019*262144 = 529493155, B = 304988057362, arrivals 89/208. -/
theorem cell17_arrivals :
    iter 89 304988057362 = 1 ∧ iter 208 2744892516257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304988057362 ↔ P 2744892516257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 304988057362 ≠ iter k 2744892516257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2019: u = 93347 + 2019*524288 = 1058630819, B = 609771351826, arrivals 209/209. -/
theorem cell18_arrivals :
    iter 209 609771351826 = 1 ∧ iter 209 5487942166433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609771351826 ↔ P 5487942166433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 87, value 47909. -/
theorem cell18_meet : iter 87 609771351826 = iter 87 5487942166433 := by
  decide +kernel
/-- Cell 28 at j = 2019: u = 409824419 + 2019*452984832 = 914986200227, B = 527032051330834, arrivals 176/176. -/
theorem cell28_arrivals :
    iter 176 527032051330834 = 1 ∧ iter 176 4743288461977505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527032051330834 ↔ P 4743288461977505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 34819381946. -/
theorem cell28_meet : iter 44 527032051330834 = iter 44 4743288461977505 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2019: [0, 3, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2325970 ≠ iter k 20933729 ∧
    iter k 18613522 ≠ iter k 167521697 ∧
    iter k 2381803282 ≠ iter k 21436229537 ∧
    iter k 4764102418 ≠ iter k 42876921761 ∧
    iter k 304988057362 ≠ iter k 2744892516257 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2019

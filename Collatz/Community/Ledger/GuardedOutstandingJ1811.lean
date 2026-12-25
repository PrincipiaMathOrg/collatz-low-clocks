set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1811.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1811, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1811 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1811.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1811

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










/-- Cell 0 at j = 1811: u = 0 + 1811*2 = 3622, B = 2086354, arrivals 75/75. -/
theorem cell0_arrivals :
    iter 75 2086354 = 1 ∧ iter 75 18777185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2086354 ↔ P 18777185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 297398. -/
theorem cell0_meet : iter 25 2086354 = iter 25 18777185 := by
  decide +kernel
/-- Cell 1 at j = 1811: u = 1 + 1811*4 = 7245, B = 4173202, arrivals 73/157. -/
theorem cell1_arrivals :
    iter 73 4173202 = 1 ∧ iter 157 37558817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4173202 ↔ P 37558817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 4173202 = iter 156 37558817 := by
  decide +kernel
/-- Cell 2 at j = 1811: u = 7 + 1811*8 = 14495, B = 8349202, arrivals 123/139. -/
theorem cell2_arrivals :
    iter 123 8349202 = 1 ∧ iter 139 75142817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8349202 ↔ P 75142817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 8349202 = iter 138 75142817 := by
  decide +kernel
/-- Cell 3 at j = 1811: u = 11 + 1811*16 = 28987, B = 16696594, arrivals 140/113. -/
theorem cell3_arrivals :
    iter 140 16696594 = 1 ∧ iter 113 150269345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16696594 ↔ P 150269345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16696594 ≠ iter k 150269345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1811: u = 19 + 1811*32 = 57971, B = 33391378, arrivals 141/141. -/
theorem cell4_arrivals :
    iter 141 33391378 = 1 ∧ iter 141 300522401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33391378 ↔ P 300522401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 63, value 20126. -/
theorem cell4_meet : iter 63 33391378 = iter 63 300522401 := by
  decide +kernel
/-- Cell 5 at j = 1811: u = 3 + 1811*64 = 115907, B = 66762514, arrivals 142/191. -/
theorem cell5_arrivals :
    iter 142 66762514 = 1 ∧ iter 191 600862625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66762514 ↔ P 600862625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 66762514 ≠ iter k 600862625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1811: u = 99 + 1811*128 = 231907, B = 133578514, arrivals 208/154. -/
theorem cell6_arrivals :
    iter 208 133578514 = 1 ∧ iter 154 1202206625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133578514 ↔ P 1202206625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 207, value 2. -/
theorem cell6_meet : iter 207 133578514 = iter 207 1202206625 := by
  decide +kernel
/-- Cell 7 at j = 1811: u = 35 + 1811*256 = 463651, B = 267063058, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 267063058 = 1 ∧ iter 163 2403567521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267063058 ↔ P 2403567521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 90235559. -/
theorem cell7_meet : iter 19 267063058 = iter 19 2403567521 := by
  decide +kernel
/-- Cell 8 at j = 1811: u = 419 + 1811*512 = 927651, B = 534327058, arrivals 156/145. -/
theorem cell8_arrivals :
    iter 156 534327058 = 1 ∧ iter 145 4808943521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534327058 ↔ P 4808943521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 534327058 ≠ iter k 4808943521 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1811: u = 675 + 1811*1024 = 1855139, B = 1068560146, arrivals 81/184. -/
theorem cell9_arrivals :
    iter 81 1068560146 = 1 ∧ iter 184 9617041313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068560146 ↔ P 9617041313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1068560146 ≠ iter k 9617041313 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1811: u = 163 + 1811*2048 = 3709091, B = 2136436498, arrivals 128/85. -/
theorem cell10_arrivals :
    iter 128 2136436498 = 1 ∧ iter 85 19227928481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2136436498 ↔ P 19227928481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2136436498 ≠ iter k 19227928481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1811: u = 1187 + 1811*4096 = 7419043, B = 4273368850, arrivals 140/167. -/
theorem cell11_arrivals :
    iter 140 4273368850 = 1 ∧ iter 167 38460319649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4273368850 ↔ P 38460319649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4273368850 ≠ iter k 38460319649 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1811: u = 7331 + 1811*8192 = 14843043, B = 8549592850, arrivals 149/149. -/
theorem cell12_arrivals :
    iter 149 8549592850 = 1 ∧ iter 149 76946335649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8549592850 ↔ P 76946335649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 106, value 2045. -/
theorem cell12_meet : iter 106 8549592850 = iter 106 76946335649 := by
  decide +kernel
/-- Cell 13 at j = 1811: u = 3235 + 1811*16384 = 29674659, B = 17092603666, arrivals 169/245. -/
theorem cell13_arrivals :
    iter 169 17092603666 = 1 ∧ iter 245 153833432993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17092603666 ↔ P 153833432993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 244, value 2. -/
theorem cell13_meet : iter 244 17092603666 = iter 244 153833432993 := by
  decide +kernel
/-- Cell 14 at j = 1811: u = 11427 + 1811*32768 = 59354275, B = 34188062482, arrivals 151/273. -/
theorem cell14_arrivals :
    iter 151 34188062482 = 1 ∧ iter 273 307692562337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34188062482 ↔ P 307692562337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 272, value 2. -/
theorem cell14_meet : iter 272 34188062482 = iter 272 307692562337 := by
  decide +kernel
/-- Cell 16 at j = 1811: u = 27811 + 1811*131072 = 237399203, B = 136741941010, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 136741941010 = 1 ∧ iter 126 1230677469089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136741941010 ↔ P 1230677469089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 90, value 12089. -/
theorem cell16_meet : iter 90 136741941010 = iter 90 1230677469089 := by
  decide +kernel
/-- Cell 17 at j = 1811: u = 224419 + 1811*262144 = 474967203, B = 273581109010, arrivals 211/192. -/
theorem cell17_arrivals :
    iter 211 273581109010 = 1 ∧ iter 192 2462229981089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273581109010 ↔ P 2462229981089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 273581109010 ≠ iter k 2462229981089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1811: u = 93347 + 1811*524288 = 949578915, B = 546957455122, arrivals 204/193. -/
theorem cell18_arrivals :
    iter 204 546957455122 = 1 ∧ iter 193 4922617096097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546957455122 ↔ P 4922617096097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 546957455122 ≠ iter k 4922617096097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1811: u = 409824419 + 1811*452984832 = 820765355171, B = 472760844578578, arrivals 198/198. -/
theorem cell28_arrivals :
    iter 198 472760844578578 = 1 ∧ iter 198 4254847601207201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472760844578578 ↔ P 4254847601207201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 176, value 533. -/
theorem cell28_meet : iter 176 472760844578578 = iter 176 4254847601207201 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1811: [3, 5, 8, 9, 10, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16696594 ≠ iter k 150269345 ∧
    iter k 66762514 ≠ iter k 600862625 ∧
    iter k 534327058 ≠ iter k 4808943521 ∧
    iter k 1068560146 ≠ iter k 9617041313 ∧
    iter k 2136436498 ≠ iter k 19227928481 ∧
    iter k 4273368850 ≠ iter k 38460319649 ∧
    iter k 273581109010 ≠ iter k 2462229981089 ∧
    iter k 546957455122 ≠ iter k 4922617096097 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1811

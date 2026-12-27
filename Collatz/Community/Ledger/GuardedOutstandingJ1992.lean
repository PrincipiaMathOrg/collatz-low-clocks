set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1992.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1992, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1992 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1992.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1992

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










/-- Cell 0 at j = 1992: u = 0 + 1992*2 = 3984, B = 2294866, arrivals 126/183. -/
theorem cell0_arrivals :
    iter 126 2294866 = 1 ∧ iter 183 20653793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2294866 ↔ P 20653793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2294866 ≠ iter k 20653793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1992: u = 1 + 1992*4 = 7969, B = 4590226, arrivals 127/119. -/
theorem cell1_arrivals :
    iter 127 4590226 = 1 ∧ iter 119 41312033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4590226 ↔ P 41312033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 4590226 = iter 126 41312033 := by
  decide +kernel
/-- Cell 2 at j = 1992: u = 7 + 1992*8 = 15943, B = 9183250, arrivals 74/90. -/
theorem cell2_arrivals :
    iter 74 9183250 = 1 ∧ iter 90 82649249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9183250 ↔ P 82649249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 89, value 2. -/
theorem cell2_meet : iter 89 9183250 = iter 89 82649249 := by
  decide +kernel
/-- Cell 3 at j = 1992: u = 11 + 1992*16 = 31883, B = 18364690, arrivals 156/156. -/
theorem cell3_arrivals :
    iter 156 18364690 = 1 ∧ iter 156 165282209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18364690 ↔ P 165282209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 2208743. -/
theorem cell3_meet : iter 30 18364690 = iter 30 165282209 := by
  decide +kernel
/-- Cell 4 at j = 1992: u = 19 + 1992*32 = 63763, B = 36727570, arrivals 92/92. -/
theorem cell4_arrivals :
    iter 92 36727570 = 1 ∧ iter 92 330548129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36727570 ↔ P 330548129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 1163396. -/
theorem cell4_meet : iter 24 36727570 = iter 24 330548129 := by
  decide +kernel
/-- Cell 5 at j = 1992: u = 3 + 1992*64 = 127491, B = 73434898, arrivals 131/131. -/
theorem cell5_arrivals :
    iter 131 73434898 = 1 ∧ iter 131 660914081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73434898 ↔ P 660914081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 4652300. -/
theorem cell5_meet : iter 23 73434898 = iter 23 660914081 := by
  decide +kernel
/-- Cell 6 at j = 1992: u = 99 + 1992*128 = 255075, B = 146923282, arrivals 86/151. -/
theorem cell6_arrivals :
    iter 86 146923282 = 1 ∧ iter 151 1322309537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146923282 ↔ P 1322309537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 146923282 ≠ iter k 1322309537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1992: u = 35 + 1992*256 = 509987, B = 293752594, arrivals 79/79. -/
theorem cell7_arrivals :
    iter 79 293752594 = 1 ∧ iter 79 2643773345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293752594 ↔ P 2643773345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29408429. -/
theorem cell7_meet : iter 16 293752594 = iter 16 2643773345 := by
  decide +kernel
/-- Cell 8 at j = 1992: u = 419 + 1992*512 = 1020323, B = 587706130, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 587706130 = 1 ∧ iter 161 5289355169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587706130 ↔ P 5289355169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 44127731. -/
theorem cell8_meet : iter 18 587706130 = iter 18 5289355169 := by
  decide +kernel
/-- Cell 9 at j = 1992: u = 675 + 1992*1024 = 2040483, B = 1175318290, arrivals 154/127. -/
theorem cell9_arrivals :
    iter 154 1175318290 = 1 ∧ iter 127 10577864609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175318290 ↔ P 10577864609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1175318290 ≠ iter k 10577864609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1992: u = 163 + 1992*2048 = 4079779, B = 2349952786, arrivals 155/101. -/
theorem cell10_arrivals :
    iter 155 2349952786 = 1 ∧ iter 101 21149575073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2349952786 ↔ P 21149575073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2349952786 = iter 154 21149575073 := by
  decide +kernel
/-- Cell 11 at j = 1992: u = 1187 + 1992*4096 = 8160419, B = 4700401426, arrivals 102/91. -/
theorem cell11_arrivals :
    iter 102 4700401426 = 1 ∧ iter 91 42303612833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4700401426 ↔ P 42303612833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4700401426 ≠ iter k 42303612833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1992: u = 7331 + 1992*8192 = 16325795, B = 9403658002, arrivals 157/176. -/
theorem cell12_arrivals :
    iter 157 9403658002 = 1 ∧ iter 176 84632922017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9403658002 ↔ P 84632922017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9403658002 ≠ iter k 84632922017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1992: u = 3235 + 1992*16384 = 32640163, B = 18800733970, arrivals 158/196. -/
theorem cell13_arrivals :
    iter 158 18800733970 = 1 ∧ iter 196 169206605729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18800733970 ↔ P 169206605729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 18800733970 = iter 195 169206605729 := by
  decide +kernel
/-- Cell 14 at j = 1992: u = 11427 + 1992*32768 = 65285283, B = 37604323090, arrivals 167/224. -/
theorem cell14_arrivals :
    iter 167 37604323090 = 1 ∧ iter 224 338438907809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37604323090 ↔ P 338438907809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37604323090 ≠ iter k 338438907809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1992: u = 27811 + 1992*131072 = 261123235, B = 150406983442, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 150406983442 = 1 ∧ iter 161 1353662850977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150406983442 ↔ P 1353662850977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 82, value 378146. -/
theorem cell16_meet : iter 82 150406983442 = iter 82 1353662850977 := by
  decide +kernel
/-- Cell 17 at j = 1992: u = 224419 + 1992*262144 = 522415267, B = 300911193874, arrivals 170/170. -/
theorem cell17_arrivals :
    iter 170 300911193874 = 1 ∧ iter 170 2708200744865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300911193874 ↔ P 2708200744865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 147, value 344. -/
theorem cell17_meet : iter 147 300911193874 = iter 147 2708200744865 := by
  decide +kernel
/-- Cell 18 at j = 1992: u = 93347 + 1992*524288 = 1044475043, B = 601617624850, arrivals 109/201. -/
theorem cell18_arrivals :
    iter 109 601617624850 = 1 ∧ iter 201 5414558623649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601617624850 ↔ P 5414558623649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 601617624850 = iter 200 5414558623649 := by
  decide +kernel
/-- Cell 28 at j = 1992: u = 409824419 + 1992*452984832 = 902755609763, B = 519987231223570, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 519987231223570 = 1 ∧ iter 206 4679885081012129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519987231223570 ↔ P 4679885081012129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 162863181803. -/
theorem cell28_meet : iter 37 519987231223570 = iter 37 4679885081012129 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1992: [0, 6, 9, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2294866 ≠ iter k 20653793 ∧
    iter k 146923282 ≠ iter k 1322309537 ∧
    iter k 1175318290 ≠ iter k 10577864609 ∧
    iter k 4700401426 ≠ iter k 42303612833 ∧
    iter k 9403658002 ≠ iter k 84632922017 ∧
    iter k 37604323090 ≠ iter k 338438907809 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1992

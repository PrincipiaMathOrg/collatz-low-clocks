set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1926.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1926, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1926 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1926.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1926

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










/-- Cell 0 at j = 1926: u = 0 + 1926*2 = 3852, B = 2218834, arrivals 118/137. -/
theorem cell0_arrivals :
    iter 118 2218834 = 1 ∧ iter 137 19969505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2218834 ↔ P 19969505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2218834 ≠ iter k 19969505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1926: u = 1 + 1926*4 = 7705, B = 4438162, arrivals 127/184. -/
theorem cell1_arrivals :
    iter 127 4438162 = 1 ∧ iter 184 39943457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4438162 ↔ P 39943457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4438162 ≠ iter k 39943457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1926: u = 7 + 1926*8 = 15415, B = 8879122, arrivals 55/112. -/
theorem cell2_arrivals :
    iter 55 8879122 = 1 ∧ iter 112 79912097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8879122 ↔ P 79912097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8879122 ≠ iter k 79912097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1926: u = 11 + 1926*16 = 30827, B = 17756434, arrivals 113/167. -/
theorem cell3_arrivals :
    iter 113 17756434 = 1 ∧ iter 167 159807905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17756434 ↔ P 159807905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 166, value 2. -/
theorem cell3_meet : iter 166 17756434 = iter 166 159807905 := by
  decide +kernel
/-- Cell 4 at j = 1926: u = 19 + 1926*32 = 61651, B = 35511058, arrivals 141/187. -/
theorem cell4_arrivals :
    iter 141 35511058 = 1 ∧ iter 187 319599521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35511058 ↔ P 319599521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 186, value 2. -/
theorem cell4_meet : iter 186 35511058 = iter 186 319599521 := by
  decide +kernel
/-- Cell 5 at j = 1926: u = 3 + 1926*64 = 123267, B = 71001874, arrivals 134/134. -/
theorem cell5_arrivals :
    iter 134 71001874 = 1 ∧ iter 134 639016865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71001874 ↔ P 639016865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 2530217. -/
theorem cell5_meet : iter 27 71001874 = iter 27 639016865 := by
  decide +kernel
/-- Cell 6 at j = 1926: u = 99 + 1926*128 = 246627, B = 142057234, arrivals 189/132. -/
theorem cell6_arrivals :
    iter 189 142057234 = 1 ∧ iter 132 1278515105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142057234 ↔ P 1278515105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 142057234 ≠ iter k 1278515105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1926: u = 35 + 1926*256 = 493091, B = 284020498, arrivals 209/101. -/
theorem cell7_arrivals :
    iter 209 284020498 = 1 ∧ iter 101 2556184481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284020498 ↔ P 2556184481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 208, value 2. -/
theorem cell7_meet : iter 208 284020498 = iter 208 2556184481 := by
  decide +kernel
/-- Cell 8 at j = 1926: u = 419 + 1926*512 = 986531, B = 568241938, arrivals 134/102. -/
theorem cell8_arrivals :
    iter 134 568241938 = 1 ∧ iter 102 5114177441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568241938 ↔ P 5114177441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 133, value 2. -/
theorem cell8_meet : iter 133 568241938 = iter 133 5114177441 := by
  decide +kernel
/-- Cell 9 at j = 1926: u = 675 + 1926*1024 = 1972899, B = 1136389906, arrivals 192/192. -/
theorem cell9_arrivals :
    iter 192 1136389906 = 1 ∧ iter 192 10227509153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1136389906 ↔ P 10227509153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 186, value 20. -/
theorem cell9_meet : iter 186 1136389906 = iter 186 10227509153 := by
  decide +kernel
/-- Cell 10 at j = 1926: u = 163 + 1926*2048 = 3944611, B = 2272096018, arrivals 104/193. -/
theorem cell10_arrivals :
    iter 104 2272096018 = 1 ∧ iter 193 20448864161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2272096018 ↔ P 20448864161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2272096018 ≠ iter k 20448864161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1926: u = 1187 + 1926*4096 = 7890083, B = 4544687890, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 4544687890 = 1 ∧ iter 137 40902191009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4544687890 ↔ P 40902191009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 32427380. -/
theorem cell11_meet : iter 42 4544687890 = iter 42 40902191009 := by
  decide +kernel
/-- Cell 12 at j = 1926: u = 7331 + 1926*8192 = 15785123, B = 9092230930, arrivals 195/195. -/
theorem cell12_arrivals :
    iter 195 9092230930 = 1 ∧ iter 195 81830078369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9092230930 ↔ P 81830078369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 129, value 47. -/
theorem cell12_meet : iter 129 9092230930 = iter 129 81830078369 := by
  decide +kernel
/-- Cell 13 at j = 1926: u = 3235 + 1926*16384 = 31558819, B = 18177879826, arrivals 139/215. -/
theorem cell13_arrivals :
    iter 139 18177879826 = 1 ∧ iter 215 163600918433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18177879826 ↔ P 163600918433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 214, value 2. -/
theorem cell13_meet : iter 214 18177879826 = iter 214 163600918433 := by
  decide +kernel
/-- Cell 14 at j = 1926: u = 11427 + 1926*32768 = 63122595, B = 36358614802, arrivals 197/159. -/
theorem cell14_arrivals :
    iter 197 36358614802 = 1 ∧ iter 159 327227533217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36358614802 ↔ P 327227533217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 36358614802 = iter 196 327227533217 := by
  decide +kernel
/-- Cell 16 at j = 1926: u = 27811 + 1926*131072 = 252472483, B = 145424150290, arrivals 110/161. -/
theorem cell16_arrivals :
    iter 110 145424150290 = 1 ∧ iter 161 1308817352609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145424150290 ↔ P 1308817352609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 145424150290 ≠ iter k 1308817352609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1926: u = 224419 + 1926*262144 = 505113763, B = 290945527570, arrivals 111/195. -/
theorem cell17_arrivals :
    iter 111 290945527570 = 1 ∧ iter 195 2618509748129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290945527570 ↔ P 2618509748129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 194, value 2. -/
theorem cell17_meet : iter 194 290945527570 = iter 194 2618509748129 := by
  decide +kernel
/-- Cell 18 at j = 1926: u = 93347 + 1926*524288 = 1009872035, B = 581686292242, arrivals 201/201. -/
theorem cell18_arrivals :
    iter 201 581686292242 = 1 ∧ iter 201 5235176630177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581686292242 ↔ P 5235176630177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 324992. -/
theorem cell18_meet : iter 81 581686292242 = iter 81 5235176630177 := by
  decide +kernel
/-- Cell 28 at j = 1926: u = 409824419 + 1926*452984832 = 872858610851, B = 502766559850258, arrivals 206/252. -/
theorem cell28_arrivals :
    iter 206 502766559850258 = 1 ∧ iter 252 4524899038652321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502766559850258 ↔ P 4524899038652321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 251, value 2. -/
theorem cell28_meet : iter 251 502766559850258 = iter 251 4524899038652321 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1926: [0, 1, 2, 6, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2218834 ≠ iter k 19969505 ∧
    iter k 4438162 ≠ iter k 39943457 ∧
    iter k 8879122 ≠ iter k 79912097 ∧
    iter k 142057234 ≠ iter k 1278515105 ∧
    iter k 2272096018 ≠ iter k 20448864161 ∧
    iter k 145424150290 ≠ iter k 1308817352609 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1926

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1247.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1247, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1247 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1247.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1247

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










/-- Cell 0 at j = 1247: u = 0 + 1247*2 = 2494, B = 1436626, arrivals 119/81. -/
theorem cell0_arrivals :
    iter 119 1436626 = 1 ∧ iter 81 12929633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1436626 ↔ P 12929633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 1436626 = iter 118 12929633 := by
  decide +kernel
/-- Cell 1 at j = 1247: u = 1 + 1247*4 = 4989, B = 2873746, arrivals 85/134. -/
theorem cell1_arrivals :
    iter 85 2873746 = 1 ∧ iter 134 25863713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2873746 ↔ P 25863713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2873746 ≠ iter k 25863713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1247: u = 7 + 1247*8 = 9983, B = 5750290, arrivals 205/86. -/
theorem cell2_arrivals :
    iter 205 5750290 = 1 ∧ iter 86 51752609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5750290 ↔ P 51752609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5750290 ≠ iter k 51752609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1247: u = 11 + 1247*16 = 19963, B = 11498770, arrivals 141/160. -/
theorem cell3_arrivals :
    iter 141 11498770 = 1 ∧ iter 160 103488929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11498770 ↔ P 103488929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11498770 ≠ iter k 103488929 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1247: u = 19 + 1247*32 = 39923, B = 22995730, arrivals 161/123. -/
theorem cell4_arrivals :
    iter 161 22995730 = 1 ∧ iter 123 206961569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22995730 ↔ P 206961569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 22995730 = iter 160 206961569 := by
  decide +kernel
/-- Cell 5 at j = 1247: u = 3 + 1247*64 = 79811, B = 45971218, arrivals 154/86. -/
theorem cell5_arrivals :
    iter 154 45971218 = 1 ∧ iter 86 413740961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45971218 ↔ P 413740961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 45971218 = iter 153 413740961 := by
  decide +kernel
/-- Cell 6 at j = 1247: u = 99 + 1247*128 = 159715, B = 91995922, arrivals 87/209. -/
theorem cell6_arrivals :
    iter 87 91995922 = 1 ∧ iter 209 827963297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91995922 ↔ P 827963297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 208, value 2. -/
theorem cell6_meet : iter 208 91995922 = iter 208 827963297 := by
  decide +kernel
/-- Cell 7 at j = 1247: u = 35 + 1247*256 = 319267, B = 183897874, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 183897874 = 1 ∧ iter 164 1655080865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183897874 ↔ P 1655080865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 41423744. -/
theorem cell7_meet : iter 18 183897874 = iter 18 1655080865 := by
  decide +kernel
/-- Cell 8 at j = 1247: u = 419 + 1247*512 = 638883, B = 367996690, arrivals 146/119. -/
theorem cell8_arrivals :
    iter 146 367996690 = 1 ∧ iter 119 3311970209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367996690 ↔ P 3311970209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 367996690 ≠ iter k 3311970209 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1247: u = 675 + 1247*1024 = 1277603, B = 735899410, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 735899410 = 1 ∧ iter 128 6623094689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735899410 ↔ P 6623094689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 13112219. -/
theorem cell9_meet : iter 28 735899410 = iter 28 6623094689 := by
  decide +kernel
/-- Cell 10 at j = 1247: u = 163 + 1247*2048 = 2554019, B = 1471115026, arrivals 129/140. -/
theorem cell10_arrivals :
    iter 129 1471115026 = 1 ∧ iter 140 13240035233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1471115026 ↔ P 13240035233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1471115026 ≠ iter k 13240035233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1247: u = 1187 + 1247*4096 = 5108899, B = 2942725906, arrivals 149/160. -/
theorem cell11_arrivals :
    iter 149 2942725906 = 1 ∧ iter 160 26484533153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2942725906 ↔ P 26484533153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2942725906 ≠ iter k 26484533153 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1247: u = 7331 + 1247*8192 = 10222755, B = 5888306962, arrivals 96/131. -/
theorem cell12_arrivals :
    iter 96 5888306962 = 1 ∧ iter 131 52994762657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5888306962 ↔ P 52994762657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5888306962 ≠ iter k 52994762657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1247: u = 3235 + 1247*16384 = 20434083, B = 11770031890, arrivals 97/94. -/
theorem cell13_arrivals :
    iter 97 11770031890 = 1 ∧ iter 94 105930287009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11770031890 ↔ P 105930287009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11770031890 ≠ iter k 105930287009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1247: u = 11427 + 1247*32768 = 40873123, B = 23542918930, arrivals 179/163. -/
theorem cell14_arrivals :
    iter 179 23542918930 = 1 ∧ iter 163 211886270369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23542918930 ↔ P 211886270369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 23542918930 = iter 178 211886270369 := by
  decide +kernel
/-- Cell 16 at j = 1247: u = 27811 + 1247*131072 = 163474595, B = 94161366802, arrivals 211/135. -/
theorem cell16_arrivals :
    iter 211 94161366802 = 1 ∧ iter 135 847452301217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94161366802 ↔ P 847452301217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 94161366802 = iter 210 847452301217 := by
  decide +kernel
/-- Cell 17 at j = 1247: u = 224419 + 1247*262144 = 327117987, B = 188419960594, arrivals 220/166. -/
theorem cell17_arrivals :
    iter 220 188419960594 = 1 ∧ iter 166 1695779645345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188419960594 ↔ P 1695779645345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 188419960594 = iter 219 1695779645345 := by
  decide +kernel
/-- Cell 18 at j = 1247: u = 93347 + 1247*524288 = 653880483, B = 376635158290, arrivals 129/129. -/
theorem cell18_arrivals :
    iter 129 376635158290 = 1 ∧ iter 129 3389716424609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376635158290 ↔ P 3389716424609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 224714. -/
theorem cell18_meet : iter 92 376635158290 = iter 92 3389716424609 := by
  decide +kernel
/-- Cell 28 at j = 1247: u = 409824419 + 1247*452984832 = 565281909923, B = 325602380115730, arrivals 188/237. -/
theorem cell28_arrivals :
    iter 188 325602380115730 = 1 ∧ iter 237 2930421421041569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325602380115730 ↔ P 2930421421041569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 325602380115730 ≠ iter k 2930421421041569 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1247: [1, 2, 3, 8, 10, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2873746 ≠ iter k 25863713 ∧
    iter k 5750290 ≠ iter k 51752609 ∧
    iter k 11498770 ≠ iter k 103488929 ∧
    iter k 367996690 ≠ iter k 3311970209 ∧
    iter k 1471115026 ≠ iter k 13240035233 ∧
    iter k 2942725906 ≠ iter k 26484533153 ∧
    iter k 5888306962 ≠ iter k 52994762657 ∧
    iter k 11770031890 ≠ iter k 105930287009 ∧
    iter k 325602380115730 ≠ iter k 2930421421041569 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1247

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1931.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1931, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1931 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1931.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1931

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










/-- Cell 0 at j = 1931: u = 0 + 1931*2 = 3862, B = 2224594, arrivals 110/126. -/
theorem cell0_arrivals :
    iter 110 2224594 = 1 ∧ iter 126 20021345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2224594 ↔ P 20021345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 2224594 = iter 125 20021345 := by
  decide +kernel
/-- Cell 1 at j = 1931: u = 1 + 1931*4 = 7725, B = 4449682, arrivals 81/81. -/
theorem cell1_arrivals :
    iter 81 4449682 = 1 ∧ iter 81 40047137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4449682 ↔ P 40047137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 71, value 11. -/
theorem cell1_meet : iter 71 4449682 = iter 71 40047137 := by
  decide +kernel
/-- Cell 2 at j = 1931: u = 7 + 1931*8 = 15455, B = 8902162, arrivals 96/96. -/
theorem cell2_arrivals :
    iter 96 8902162 = 1 ∧ iter 96 80119457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8902162 ↔ P 80119457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 713783. -/
theorem cell2_meet : iter 29 8902162 = iter 29 80119457 := by
  decide +kernel
/-- Cell 3 at j = 1931: u = 11 + 1931*16 = 30907, B = 17802514, arrivals 197/205. -/
theorem cell3_arrivals :
    iter 197 17802514 = 1 ∧ iter 205 160222625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17802514 ↔ P 160222625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 204, value 2. -/
theorem cell3_meet : iter 204 17802514 = iter 204 160222625 := by
  decide +kernel
/-- Cell 4 at j = 1931: u = 19 + 1931*32 = 61811, B = 35603218, arrivals 84/98. -/
theorem cell4_arrivals :
    iter 84 35603218 = 1 ∧ iter 98 320428961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35603218 ↔ P 320428961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 97, value 2. -/
theorem cell4_meet : iter 97 35603218 = iter 97 320428961 := by
  decide +kernel
/-- Cell 5 at j = 1931: u = 3 + 1931*64 = 123587, B = 71186194, arrivals 99/131. -/
theorem cell5_arrivals :
    iter 99 71186194 = 1 ∧ iter 131 640675745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71186194 ↔ P 640675745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 130, value 2. -/
theorem cell5_meet : iter 130 71186194 = iter 130 640675745 := by
  decide +kernel
/-- Cell 6 at j = 1931: u = 99 + 1931*128 = 247267, B = 142425874, arrivals 162/116. -/
theorem cell6_arrivals :
    iter 162 142425874 = 1 ∧ iter 116 1281832865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142425874 ↔ P 1281832865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 161, value 2. -/
theorem cell6_meet : iter 161 142425874 = iter 161 1281832865 := by
  decide +kernel
/-- Cell 7 at j = 1931: u = 35 + 1931*256 = 494371, B = 284757778, arrivals 133/190. -/
theorem cell7_arrivals :
    iter 133 284757778 = 1 ∧ iter 190 2562820001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284757778 ↔ P 2562820001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 284757778 ≠ iter k 2562820001 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1931: u = 419 + 1931*512 = 989091, B = 569716498, arrivals 145/202. -/
theorem cell8_arrivals :
    iter 145 569716498 = 1 ∧ iter 202 5127448481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569716498 ↔ P 5127448481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 569716498 ≠ iter k 5127448481 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1931: u = 675 + 1931*1024 = 1978019, B = 1139339026, arrivals 165/146. -/
theorem cell9_arrivals :
    iter 165 1139339026 = 1 ∧ iter 146 10254051233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139339026 ↔ P 10254051233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1139339026 ≠ iter k 10254051233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1931: u = 163 + 1931*2048 = 3954851, B = 2277994258, arrivals 120/307. -/
theorem cell10_arrivals :
    iter 120 2277994258 = 1 ∧ iter 307 20501948321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2277994258 ↔ P 20501948321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2277994258 ≠ iter k 20501948321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1931: u = 1187 + 1931*4096 = 7910563, B = 4556484370, arrivals 91/202. -/
theorem cell11_arrivals :
    iter 91 4556484370 = 1 ∧ iter 202 41008359329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4556484370 ↔ P 41008359329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4556484370 ≠ iter k 41008359329 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1931: u = 7331 + 1931*8192 = 15826083, B = 9115823890, arrivals 122/138. -/
theorem cell12_arrivals :
    iter 122 9115823890 = 1 ∧ iter 138 82042415009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9115823890 ↔ P 82042415009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 2. -/
theorem cell12_meet : iter 137 9115823890 = iter 137 82042415009 := by
  decide +kernel
/-- Cell 13 at j = 1931: u = 3235 + 1931*16384 = 31640739, B = 18225065746, arrivals 123/177. -/
theorem cell13_arrivals :
    iter 123 18225065746 = 1 ∧ iter 177 164025591713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18225065746 ↔ P 164025591713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 176, value 2. -/
theorem cell13_meet : iter 176 18225065746 = iter 176 164025591713 := by
  decide +kernel
/-- Cell 14 at j = 1931: u = 11427 + 1931*32768 = 63286435, B = 36452986642, arrivals 108/197. -/
theorem cell14_arrivals :
    iter 108 36452986642 = 1 ∧ iter 197 328076879777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36452986642 ↔ P 328076879777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36452986642 ≠ iter k 328076879777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1931: u = 27811 + 1931*131072 = 253127843, B = 145801637650, arrivals 199/96. -/
theorem cell16_arrivals :
    iter 199 145801637650 = 1 ∧ iter 96 1312214738849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145801637650 ↔ P 1312214738849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 145801637650 ≠ iter k 1312214738849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1931: u = 224419 + 1931*262144 = 506424483, B = 291700502290, arrivals 208/208. -/
theorem cell17_arrivals :
    iter 208 291700502290 = 1 ∧ iter 208 2625304520609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291700502290 ↔ P 2625304520609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 109, value 2116901. -/
theorem cell17_meet : iter 109 291700502290 = iter 109 2625304520609 := by
  decide +kernel
/-- Cell 18 at j = 1931: u = 93347 + 1931*524288 = 1012493475, B = 583196241682, arrivals 144/209. -/
theorem cell18_arrivals :
    iter 144 583196241682 = 1 ∧ iter 209 5248766175137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583196241682 ↔ P 5248766175137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 583196241682 ≠ iter k 5248766175137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1931: u = 409824419 + 1931*452984832 = 875123535011, B = 504071156166418, arrivals 244/244. -/
theorem cell28_arrivals :
    iter 244 504071156166418 = 1 ∧ iter 244 4536640405497761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504071156166418 ↔ P 4536640405497761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 563248280. -/
theorem cell28_meet : iter 80 504071156166418 = iter 80 4536640405497761 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1931: [7, 8, 9, 10, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 284757778 ≠ iter k 2562820001 ∧
    iter k 569716498 ≠ iter k 5127448481 ∧
    iter k 1139339026 ≠ iter k 10254051233 ∧
    iter k 2277994258 ≠ iter k 20501948321 ∧
    iter k 4556484370 ≠ iter k 41008359329 ∧
    iter k 36452986642 ≠ iter k 328076879777 ∧
    iter k 145801637650 ≠ iter k 1312214738849 ∧
    iter k 583196241682 ≠ iter k 5248766175137 :=
  ⟨cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1931

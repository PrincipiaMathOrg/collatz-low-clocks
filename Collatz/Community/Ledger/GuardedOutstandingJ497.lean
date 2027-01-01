set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 497.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 497, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 497 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 497.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ497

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










/-- Cell 0 at j = 497: u = 0 + 497*2 = 994, B = 572626, arrivals 54/143. -/
theorem cell0_arrivals :
    iter 54 572626 = 1 ∧ iter 143 5153633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572626 ↔ P 5153633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 572626 ≠ iter k 5153633 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 497: u = 1 + 497*4 = 1989, B = 1145746, arrivals 71/71. -/
theorem cell1_arrivals :
    iter 71 1145746 = 1 ∧ iter 71 10311713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145746 ↔ P 10311713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 8066. -/
theorem cell1_meet : iter 23 1145746 = iter 23 10311713 := by
  decide +kernel
/-- Cell 2 at j = 497: u = 7 + 497*8 = 3983, B = 2294290, arrivals 72/91. -/
theorem cell2_arrivals :
    iter 72 2294290 = 1 ∧ iter 91 20648609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2294290 ↔ P 20648609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2294290 ≠ iter k 20648609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 497: u = 11 + 497*16 = 7963, B = 4586770, arrivals 92/146. -/
theorem cell3_arrivals :
    iter 92 4586770 = 1 ∧ iter 146 41280929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4586770 ↔ P 41280929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 145, value 2. -/
theorem cell3_meet : iter 145 4586770 = iter 145 41280929 := by
  decide +kernel
/-- Cell 4 at j = 497: u = 19 + 497*32 = 15923, B = 9171730, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 9171730 = 1 ∧ iter 120 82545569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9171730 ↔ P 82545569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 206831. -/
theorem cell4_meet : iter 34 9171730 = iter 34 82545569 := by
  decide +kernel
/-- Cell 5 at j = 497: u = 3 + 497*64 = 31811, B = 18323218, arrivals 129/148. -/
theorem cell5_arrivals :
    iter 129 18323218 = 1 ∧ iter 148 164908961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18323218 ↔ P 164908961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 18323218 ≠ iter k 164908961 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 497: u = 99 + 497*128 = 63715, B = 36699922, arrivals 92/271. -/
theorem cell6_arrivals :
    iter 92 36699922 = 1 ∧ iter 271 330299297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36699922 ↔ P 330299297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 36699922 ≠ iter k 330299297 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 497: u = 35 + 497*256 = 127267, B = 73305874, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 73305874 = 1 ∧ iter 150 659752865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73305874 ↔ P 659752865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 11008298. -/
theorem cell7_meet : iter 17 73305874 = iter 17 659752865 := by
  decide +kernel
/-- Cell 8 at j = 497: u = 419 + 497*512 = 254883, B = 146812690, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 146812690 = 1 ∧ iter 132 1321314209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146812690 ↔ P 1321314209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 12401309. -/
theorem cell8_meet : iter 21 146812690 = iter 21 1321314209 := by
  decide +kernel
/-- Cell 9 at j = 497: u = 675 + 497*1024 = 509603, B = 293531410, arrivals 133/133. -/
theorem cell9_arrivals :
    iter 133 293531410 = 1 ∧ iter 133 2641782689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293531410 ↔ P 2641782689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 12397340. -/
theorem cell9_meet : iter 22 293531410 = iter 22 2641782689 := by
  decide +kernel
/-- Cell 10 at j = 497: u = 163 + 497*2048 = 1018019, B = 586379026, arrivals 153/96. -/
theorem cell10_arrivals :
    iter 153 586379026 = 1 ∧ iter 96 5277411233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586379026 ↔ P 5277411233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 586379026 ≠ iter k 5277411233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 497: u = 1187 + 497*4096 = 2036899, B = 1173253906, arrivals 173/146. -/
theorem cell11_arrivals :
    iter 173 1173253906 = 1 ∧ iter 146 10559285153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1173253906 ↔ P 10559285153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1173253906 ≠ iter k 10559285153 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 497: u = 7331 + 497*8192 = 4078755, B = 2349362962, arrivals 101/101. -/
theorem cell12_arrivals :
    iter 101 2349362962 = 1 ∧ iter 101 21144266657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2349362962 ↔ P 21144266657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 70, value 11063. -/
theorem cell12_meet : iter 70 2349362962 = iter 70 21144266657 := by
  decide +kernel
/-- Cell 13 at j = 497: u = 3235 + 497*16384 = 8146083, B = 4692143890, arrivals 118/240. -/
theorem cell13_arrivals :
    iter 118 4692143890 = 1 ∧ iter 240 42229295009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4692143890 ↔ P 42229295009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 239, value 2. -/
theorem cell13_meet : iter 239 4692143890 = iter 239 42229295009 := by
  decide +kernel
/-- Cell 14 at j = 497: u = 11427 + 497*32768 = 16297123, B = 9387142930, arrivals 149/241. -/
theorem cell14_arrivals :
    iter 149 9387142930 = 1 ∧ iter 241 84484286369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9387142930 ↔ P 84484286369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 240, value 2. -/
theorem cell14_meet : iter 240 9387142930 = iter 240 84484286369 := by
  decide +kernel
/-- Cell 16 at j = 497: u = 27811 + 497*131072 = 65170595, B = 37538262802, arrivals 159/159. -/
theorem cell16_arrivals :
    iter 159 37538262802 = 1 ∧ iter 159 337844365217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37538262802 ↔ P 337844365217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 67, value 52373. -/
theorem cell16_meet : iter 67 37538262802 = iter 67 337844365217 := by
  decide +kernel
/-- Cell 17 at j = 497: u = 224419 + 497*262144 = 130509987, B = 75173752594, arrivals 141/106. -/
theorem cell17_arrivals :
    iter 141 75173752594 = 1 ∧ iter 106 676563773345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75173752594 ↔ P 676563773345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 75173752594 ≠ iter k 676563773345 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 497: u = 93347 + 497*524288 = 260664483, B = 150142742290, arrivals 245/218. -/
theorem cell18_arrivals :
    iter 245 150142742290 = 1 ∧ iter 218 1351284680609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150142742290 ↔ P 1351284680609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 150142742290 ≠ iter k 1351284680609 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 497: u = 409824419 + 497*452984832 = 225543285923, B = 129912932691730, arrivals 250/250. -/
theorem cell28_arrivals :
    iter 250 129912932691730 = 1 ∧ iter 250 1169216394225569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129912932691730 ↔ P 1169216394225569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 106, value 1149572. -/
theorem cell28_meet : iter 106 129912932691730 = iter 106 1169216394225569 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 497: [0, 2, 5, 6, 10, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 572626 ≠ iter k 5153633 ∧
    iter k 2294290 ≠ iter k 20648609 ∧
    iter k 18323218 ≠ iter k 164908961 ∧
    iter k 36699922 ≠ iter k 330299297 ∧
    iter k 586379026 ≠ iter k 5277411233 ∧
    iter k 1173253906 ≠ iter k 10559285153 ∧
    iter k 75173752594 ≠ iter k 676563773345 ∧
    iter k 150142742290 ≠ iter k 1351284680609 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ497

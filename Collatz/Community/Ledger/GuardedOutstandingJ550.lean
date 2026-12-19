set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 550.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 550, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 550 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 550.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ550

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










/-- Cell 0 at j = 550: u = 0 + 550*2 = 1100, B = 633682, arrivals 94/159. -/
theorem cell0_arrivals :
    iter 94 633682 = 1 ∧ iter 159 5703137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633682 ↔ P 5703137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 633682 ≠ iter k 5703137 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 550: u = 1 + 550*4 = 2201, B = 1267858, arrivals 114/133. -/
theorem cell1_arrivals :
    iter 114 1267858 = 1 ∧ iter 133 11410721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1267858 ↔ P 11410721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1267858 ≠ iter k 11410721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 550: u = 7 + 550*8 = 4407, B = 2538514, arrivals 104/72. -/
theorem cell2_arrivals :
    iter 104 2538514 = 1 ∧ iter 72 22846625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2538514 ↔ P 22846625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 2538514 = iter 103 22846625 := by
  decide +kernel
/-- Cell 3 at j = 550: u = 11 + 550*16 = 8811, B = 5075218, arrivals 89/181. -/
theorem cell3_arrivals :
    iter 89 5075218 = 1 ∧ iter 181 45676961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5075218 ↔ P 45676961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 180, value 2. -/
theorem cell3_meet : iter 180 5075218 = iter 180 45676961 := by
  decide +kernel
/-- Cell 4 at j = 550: u = 19 + 550*32 = 17619, B = 10148626, arrivals 90/79. -/
theorem cell4_arrivals :
    iter 90 10148626 = 1 ∧ iter 79 91337633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10148626 ↔ P 91337633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10148626 ≠ iter k 91337633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 550: u = 3 + 550*64 = 35203, B = 20277010, arrivals 107/126. -/
theorem cell5_arrivals :
    iter 107 20277010 = 1 ∧ iter 126 182493089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20277010 ↔ P 182493089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 20277010 ≠ iter k 182493089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 550: u = 99 + 550*128 = 70499, B = 40607506, arrivals 146/146. -/
theorem cell6_arrivals :
    iter 146 40607506 = 1 ∧ iter 146 365467553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40607506 ↔ P 365467553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 51, value 1237637. -/
theorem cell6_meet : iter 51 40607506 = iter 51 365467553 := by
  decide +kernel
/-- Cell 7 at j = 550: u = 35 + 550*256 = 140835, B = 81121042, arrivals 109/93. -/
theorem cell7_arrivals :
    iter 109 81121042 = 1 ∧ iter 93 730089377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81121042 ↔ P 730089377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 108, value 2. -/
theorem cell7_meet : iter 108 81121042 = iter 108 730089377 := by
  decide +kernel
/-- Cell 8 at j = 550: u = 419 + 550*512 = 282019, B = 162443026, arrivals 94/148. -/
theorem cell8_arrivals :
    iter 94 162443026 = 1 ∧ iter 148 1461987233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162443026 ↔ P 1461987233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 147, value 2. -/
theorem cell8_meet : iter 147 162443026 = iter 147 1461987233 := by
  decide +kernel
/-- Cell 9 at j = 550: u = 675 + 550*1024 = 563875, B = 324792082, arrivals 79/195. -/
theorem cell9_arrivals :
    iter 79 324792082 = 1 ∧ iter 195 2923128737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324792082 ↔ P 2923128737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 194, value 2. -/
theorem cell9_meet : iter 194 324792082 = iter 194 2923128737 := by
  decide +kernel
/-- Cell 10 at j = 550: u = 163 + 550*2048 = 1126563, B = 648900370, arrivals 104/134. -/
theorem cell10_arrivals :
    iter 104 648900370 = 1 ∧ iter 134 5840103329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648900370 ↔ P 5840103329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 133, value 2. -/
theorem cell10_meet : iter 133 648900370 = iter 133 5840103329 := by
  decide +kernel
/-- Cell 11 at j = 550: u = 1187 + 550*4096 = 2253987, B = 1298296594, arrivals 170/170. -/
theorem cell11_arrivals :
    iter 170 1298296594 = 1 ∧ iter 170 11684669345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1298296594 ↔ P 11684669345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 92, value 776. -/
theorem cell11_meet : iter 92 1298296594 = iter 92 11684669345 := by
  decide +kernel
/-- Cell 12 at j = 550: u = 7331 + 550*8192 = 4512931, B = 2599448338, arrivals 82/136. -/
theorem cell12_arrivals :
    iter 82 2599448338 = 1 ∧ iter 136 23395035041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2599448338 ↔ P 23395035041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 135, value 2. -/
theorem cell12_meet : iter 135 2599448338 = iter 135 23395035041 := by
  decide +kernel
/-- Cell 13 at j = 550: u = 3235 + 550*16384 = 9014435, B = 5192314642, arrivals 134/256. -/
theorem cell13_arrivals :
    iter 134 5192314642 = 1 ∧ iter 256 46730831777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5192314642 ↔ P 46730831777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 255, value 2. -/
theorem cell13_meet : iter 255 5192314642 = iter 255 46730831777 := by
  decide +kernel
/-- Cell 14 at j = 550: u = 11427 + 550*32768 = 18033827, B = 10387484434, arrivals 100/192. -/
theorem cell14_arrivals :
    iter 100 10387484434 = 1 ∧ iter 192 93487359905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10387484434 ↔ P 93487359905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 191, value 2. -/
theorem cell14_meet : iter 191 10387484434 = iter 191 93487359905 := by
  decide +kernel
/-- Cell 16 at j = 550: u = 27811 + 550*131072 = 72117411, B = 41539628818, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 41539628818 = 1 ∧ iter 156 373856659361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41539628818 ↔ P 373856659361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 121, value 17885. -/
theorem cell16_meet : iter 121 41539628818 = iter 121 373856659361 := by
  decide +kernel
/-- Cell 17 at j = 550: u = 224419 + 550*262144 = 144403619, B = 83176484626, arrivals 176/176. -/
theorem cell17_arrivals :
    iter 176 83176484626 = 1 ∧ iter 176 748588361633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83176484626 ↔ P 748588361633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 86, value 117632. -/
theorem cell17_meet : iter 86 83176484626 = iter 86 748588361633 := by
  decide +kernel
/-- Cell 18 at j = 550: u = 93347 + 550*524288 = 288451747, B = 166148206354, arrivals 142/142. -/
theorem cell18_arrivals :
    iter 142 166148206354 = 1 ∧ iter 142 1495333857185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166148206354 ↔ P 1495333857185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 88, value 58745. -/
theorem cell18_meet : iter 88 166148206354 = iter 88 1495333857185 := by
  decide +kernel
/-- Cell 28 at j = 550: u = 409824419 + 550*452984832 = 249551482019, B = 143741653643026, arrivals 201/220. -/
theorem cell28_arrivals :
    iter 201 143741653643026 = 1 ∧ iter 220 1293674882787233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143741653643026 ↔ P 1293674882787233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 143741653643026 ≠ iter k 1293674882787233 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 550: [0, 1, 4, 5, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 633682 ≠ iter k 5703137 ∧
    iter k 1267858 ≠ iter k 11410721 ∧
    iter k 10148626 ≠ iter k 91337633 ∧
    iter k 20277010 ≠ iter k 182493089 ∧
    iter k 143741653643026 ≠ iter k 1293674882787233 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ550

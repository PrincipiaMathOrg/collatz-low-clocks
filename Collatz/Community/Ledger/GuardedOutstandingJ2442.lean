set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2442.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2442, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2442 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2442.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2442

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










/-- Cell 0 at j = 2442: u = 0 + 2442*2 = 4884, B = 2813266, arrivals 120/120. -/
theorem cell0_arrivals :
    iter 120 2813266 = 1 ∧ iter 120 25319393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2813266 ↔ P 25319393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 35687. -/
theorem cell0_meet : iter 38 2813266 = iter 38 25319393 := by
  decide +kernel
/-- Cell 1 at j = 2442: u = 1 + 2442*4 = 9769, B = 5627026, arrivals 224/75. -/
theorem cell1_arrivals :
    iter 224 5627026 = 1 ∧ iter 75 50643233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5627026 ↔ P 50643233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5627026 ≠ iter k 50643233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2442: u = 7 + 2442*8 = 19543, B = 11256850, arrivals 57/90. -/
theorem cell2_arrivals :
    iter 57 11256850 = 1 ∧ iter 90 101311649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11256850 ↔ P 101311649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11256850 ≠ iter k 101311649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2442: u = 11 + 2442*16 = 39083, B = 22511890, arrivals 77/123. -/
theorem cell3_arrivals :
    iter 77 22511890 = 1 ∧ iter 123 202607009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22511890 ↔ P 202607009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 22511890 = iter 122 202607009 := by
  decide +kernel
/-- Cell 4 at j = 2442: u = 19 + 2442*32 = 78163, B = 45021970, arrivals 181/81. -/
theorem cell4_arrivals :
    iter 181 45021970 = 1 ∧ iter 81 405197729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45021970 ↔ P 405197729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 180, value 2. -/
theorem cell4_meet : iter 180 45021970 = iter 180 405197729 := by
  decide +kernel
/-- Cell 5 at j = 2442: u = 3 + 2442*64 = 156291, B = 90023698, arrivals 182/182. -/
theorem cell5_arrivals :
    iter 182 90023698 = 1 ∧ iter 182 810213281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90023698 ↔ P 810213281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 36173. -/
theorem cell5_meet : iter 62 90023698 = iter 62 810213281 := by
  decide +kernel
/-- Cell 6 at j = 2442: u = 99 + 2442*128 = 312675, B = 180100882, arrivals 137/126. -/
theorem cell6_arrivals :
    iter 137 180100882 = 1 ∧ iter 126 1620907937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180100882 ↔ P 1620907937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 180100882 ≠ iter k 1620907937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2442: u = 35 + 2442*256 = 625187, B = 360107794, arrivals 127/192. -/
theorem cell7_arrivals :
    iter 127 360107794 = 1 ∧ iter 192 3240970145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360107794 ↔ P 3240970145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 360107794 ≠ iter k 3240970145 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2442: u = 419 + 2442*512 = 1250723, B = 720416530, arrivals 112/128. -/
theorem cell8_arrivals :
    iter 112 720416530 = 1 ∧ iter 128 6483748769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720416530 ↔ P 6483748769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 127, value 2. -/
theorem cell8_meet : iter 127 720416530 = iter 127 6483748769 := by
  decide +kernel
/-- Cell 9 at j = 2442: u = 675 + 2442*1024 = 2501283, B = 1440739090, arrivals 186/113. -/
theorem cell9_arrivals :
    iter 186 1440739090 = 1 ∧ iter 113 12966651809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1440739090 ↔ P 12966651809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1440739090 ≠ iter k 12966651809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2442: u = 163 + 2442*2048 = 5001379, B = 2880794386, arrivals 149/152. -/
theorem cell10_arrivals :
    iter 149 2880794386 = 1 ∧ iter 152 25927149473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2880794386 ↔ P 25927149473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2880794386 ≠ iter k 25927149473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2442: u = 1187 + 2442*4096 = 10003619, B = 5762084626, arrivals 196/85. -/
theorem cell11_arrivals :
    iter 196 5762084626 = 1 ∧ iter 85 51858761633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5762084626 ↔ P 51858761633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5762084626 ≠ iter k 51858761633 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2442: u = 7331 + 2442*8192 = 20012195, B = 11527024402, arrivals 100/208. -/
theorem cell12_arrivals :
    iter 100 11527024402 = 1 ∧ iter 208 103743219617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11527024402 ↔ P 103743219617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 11527024402 = iter 207 103743219617 := by
  decide +kernel
/-- Cell 13 at j = 2442: u = 3235 + 2442*16384 = 40012963, B = 23047466770, arrivals 228/133. -/
theorem cell13_arrivals :
    iter 228 23047466770 = 1 ∧ iter 133 207427200929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23047466770 ↔ P 207427200929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23047466770 ≠ iter k 207427200929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2442: u = 11427 + 2442*32768 = 80030883, B = 46097788690, arrivals 191/191. -/
theorem cell14_arrivals :
    iter 191 46097788690 = 1 ∧ iter 191 414880098209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46097788690 ↔ P 414880098209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 52, value 2890883. -/
theorem cell14_meet : iter 52 46097788690 = iter 52 414880098209 := by
  decide +kernel
/-- Cell 16 at j = 2442: u = 27811 + 2442*131072 = 320105635, B = 184380845842, arrivals 193/193. -/
theorem cell16_arrivals :
    iter 193 184380845842 = 1 ∧ iter 193 1659427612577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184380845842 ↔ P 1659427612577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 6852080. -/
theorem cell16_meet : iter 48 184380845842 = iter 48 1659427612577 := by
  decide +kernel
/-- Cell 17 at j = 2442: u = 224419 + 2442*262144 = 640380067, B = 368858918674, arrivals 137/213. -/
theorem cell17_arrivals :
    iter 137 368858918674 = 1 ∧ iter 213 3319730268065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368858918674 ↔ P 3319730268065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 368858918674 = iter 212 3319730268065 := by
  decide +kernel
/-- Cell 18 at j = 2442: u = 93347 + 2442*524288 = 1280404643, B = 737513074450, arrivals 138/287. -/
theorem cell18_arrivals :
    iter 138 737513074450 = 1 ∧ iter 287 6637617670049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737513074450 ↔ P 6637617670049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 737513074450 ≠ iter k 6637617670049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2442: u = 409824419 + 2442*452984832 = 1106598784163, B = 637400899677970, arrivals 246/162. -/
theorem cell28_arrivals :
    iter 246 637400899677970 = 1 ∧ iter 162 5736608097101729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637400899677970 ↔ P 5736608097101729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 245, value 2. -/
theorem cell28_meet : iter 245 637400899677970 = iter 245 5736608097101729 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2442: [1, 2, 6, 7, 9, 10, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5627026 ≠ iter k 50643233 ∧
    iter k 11256850 ≠ iter k 101311649 ∧
    iter k 180100882 ≠ iter k 1620907937 ∧
    iter k 360107794 ≠ iter k 3240970145 ∧
    iter k 1440739090 ≠ iter k 12966651809 ∧
    iter k 2880794386 ≠ iter k 25927149473 ∧
    iter k 5762084626 ≠ iter k 51858761633 ∧
    iter k 23047466770 ≠ iter k 207427200929 ∧
    iter k 737513074450 ≠ iter k 6637617670049 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2442

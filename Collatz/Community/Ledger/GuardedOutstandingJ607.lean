set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 607.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 607, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 607 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 607.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ607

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










/-- Cell 0 at j = 607: u = 0 + 607*2 = 1214, B = 699346, arrivals 194/56. -/
theorem cell0_arrivals :
    iter 194 699346 = 1 ∧ iter 56 6294113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699346 ↔ P 6294113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 193, value 2. -/
theorem cell0_meet : iter 193 699346 = iter 193 6294113 := by
  decide +kernel
/-- Cell 1 at j = 607: u = 1 + 607*4 = 2429, B = 1399186, arrivals 73/73. -/
theorem cell1_arrivals :
    iter 73 1399186 = 1 ∧ iter 73 12592673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1399186 ↔ P 12592673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 46, value 209. -/
theorem cell1_meet : iter 46 1399186 = iter 46 12592673 := by
  decide +kernel
/-- Cell 2 at j = 607: u = 7 + 607*8 = 4863, B = 2801170, arrivals 93/55. -/
theorem cell2_arrivals :
    iter 93 2801170 = 1 ∧ iter 55 25210529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2801170 ↔ P 25210529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 92, value 2. -/
theorem cell2_meet : iter 92 2801170 = iter 92 25210529 := by
  decide +kernel
/-- Cell 3 at j = 607: u = 11 + 607*16 = 9723, B = 5600530, arrivals 105/89. -/
theorem cell3_arrivals :
    iter 105 5600530 = 1 ∧ iter 89 50404769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5600530 ↔ P 50404769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 104, value 2. -/
theorem cell3_meet : iter 104 5600530 = iter 104 50404769 := by
  decide +kernel
/-- Cell 4 at j = 607: u = 19 + 607*32 = 19443, B = 11199250, arrivals 160/152. -/
theorem cell4_arrivals :
    iter 160 11199250 = 1 ∧ iter 152 100793249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11199250 ↔ P 100793249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 11199250 = iter 159 100793249 := by
  decide +kernel
/-- Cell 5 at j = 607: u = 3 + 607*64 = 38851, B = 22378258, arrivals 199/96. -/
theorem cell5_arrivals :
    iter 199 22378258 = 1 ∧ iter 96 201404321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22378258 ↔ P 201404321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 22378258 ≠ iter k 201404321 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 607: u = 99 + 607*128 = 77795, B = 44810002, arrivals 162/154. -/
theorem cell6_arrivals :
    iter 162 44810002 = 1 ∧ iter 154 403290017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44810002 ↔ P 403290017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 161, value 2. -/
theorem cell6_meet : iter 161 44810002 = iter 161 403290017 := by
  decide +kernel
/-- Cell 7 at j = 607: u = 35 + 607*256 = 155427, B = 89526034, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 89526034 = 1 ∧ iter 98 805734305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89526034 ↔ P 805734305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 20166104. -/
theorem cell7_meet : iter 18 89526034 = iter 18 805734305 := by
  decide +kernel
/-- Cell 8 at j = 607: u = 419 + 607*512 = 311203, B = 179253010, arrivals 80/156. -/
theorem cell8_arrivals :
    iter 80 179253010 = 1 ∧ iter 156 1613277089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179253010 ↔ P 1613277089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 155, value 2. -/
theorem cell8_meet : iter 155 179253010 = iter 155 1613277089 := by
  decide +kernel
/-- Cell 9 at j = 607: u = 675 + 607*1024 = 622243, B = 358412050, arrivals 165/203. -/
theorem cell9_arrivals :
    iter 165 358412050 = 1 ∧ iter 203 3225708449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358412050 ↔ P 3225708449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 202, value 2. -/
theorem cell9_meet : iter 202 358412050 = iter 202 3225708449 := by
  decide +kernel
/-- Cell 10 at j = 607: u = 163 + 607*2048 = 1243299, B = 716140306, arrivals 101/131. -/
theorem cell10_arrivals :
    iter 101 716140306 = 1 ∧ iter 131 6445262753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716140306 ↔ P 6445262753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 130, value 2. -/
theorem cell10_meet : iter 130 716140306 = iter 130 6445262753 := by
  decide +kernel
/-- Cell 11 at j = 607: u = 1187 + 607*4096 = 2487459, B = 1432776466, arrivals 102/186. -/
theorem cell11_arrivals :
    iter 102 1432776466 = 1 ∧ iter 186 12894988193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1432776466 ↔ P 12894988193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 1432776466 = iter 185 12894988193 := by
  decide +kernel
/-- Cell 12 at j = 607: u = 7331 + 607*8192 = 4979875, B = 2868408082, arrivals 98/244. -/
theorem cell12_arrivals :
    iter 98 2868408082 = 1 ∧ iter 244 25815672737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2868408082 ↔ P 25815672737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 243, value 2. -/
theorem cell12_meet : iter 243 2868408082 = iter 243 25815672737 := by
  decide +kernel
/-- Cell 13 at j = 607: u = 3235 + 607*16384 = 9948323, B = 5730234130, arrivals 123/207. -/
theorem cell13_arrivals :
    iter 123 5730234130 = 1 ∧ iter 207 51572107169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5730234130 ↔ P 51572107169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 5730234130 = iter 206 51572107169 := by
  decide +kernel
/-- Cell 14 at j = 607: u = 11427 + 607*32768 = 19901603, B = 11463323410, arrivals 189/124. -/
theorem cell14_arrivals :
    iter 189 11463323410 = 1 ∧ iter 124 103169910689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11463323410 ↔ P 103169910689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11463323410 ≠ iter k 103169910689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 607: u = 27811 + 607*131072 = 79588515, B = 45842984722, arrivals 134/126. -/
theorem cell16_arrivals :
    iter 134 45842984722 = 1 ∧ iter 126 412586862497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45842984722 ↔ P 412586862497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 133, value 2. -/
theorem cell16_meet : iter 133 45842984722 = iter 133 412586862497 := by
  decide +kernel
/-- Cell 17 at j = 607: u = 224419 + 607*262144 = 159345827, B = 91783196434, arrivals 119/192. -/
theorem cell17_arrivals :
    iter 119 91783196434 = 1 ∧ iter 192 826048767905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91783196434 ↔ P 826048767905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 91783196434 ≠ iter k 826048767905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 607: u = 93347 + 607*524288 = 318336163, B = 183361629970, arrivals 193/139. -/
theorem cell18_arrivals :
    iter 193 183361629970 = 1 ∧ iter 139 1650254669729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183361629970 ↔ P 1650254669729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 192, value 2. -/
theorem cell18_meet : iter 192 183361629970 = iter 192 1650254669729 := by
  decide +kernel
/-- Cell 28 at j = 607: u = 409824419 + 607*452984832 = 275371617443, B = 158614051647250, arrivals 236/236. -/
theorem cell28_arrivals :
    iter 236 158614051647250 = 1 ∧ iter 236 1427526464825249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158614051647250 ↔ P 1427526464825249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 88, value 692327. -/
theorem cell28_meet : iter 88 158614051647250 = iter 88 1427526464825249 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 607: [5, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22378258 ≠ iter k 201404321 ∧
    iter k 11463323410 ≠ iter k 103169910689 ∧
    iter k 91783196434 ≠ iter k 826048767905 :=
  ⟨cell5_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ607

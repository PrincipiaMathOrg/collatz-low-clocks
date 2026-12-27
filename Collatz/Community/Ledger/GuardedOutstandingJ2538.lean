set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2538.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2538, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2538 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2538.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2538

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










/-- Cell 0 at j = 2538: u = 0 + 2538*2 = 5076, B = 2923858, arrivals 139/101. -/
theorem cell0_arrivals :
    iter 139 2923858 = 1 ∧ iter 101 26314721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2923858 ↔ P 26314721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 2923858 = iter 138 26314721 := by
  decide +kernel
/-- Cell 1 at j = 2538: u = 1 + 2538*4 = 10153, B = 5848210, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 5848210 = 1 ∧ iter 83 52633889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5848210 ↔ P 52633889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 52103. -/
theorem cell1_meet : iter 29 5848210 = iter 29 52633889 := by
  decide +kernel
/-- Cell 2 at j = 2538: u = 7 + 2538*8 = 20311, B = 11699218, arrivals 68/187. -/
theorem cell2_arrivals :
    iter 68 11699218 = 1 ∧ iter 187 105292961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11699218 ↔ P 105292961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11699218 ≠ iter k 105292961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2538: u = 11 + 2538*16 = 40619, B = 23396626, arrivals 50/207. -/
theorem cell3_arrivals :
    iter 50 23396626 = 1 ∧ iter 207 210569633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23396626 ↔ P 210569633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23396626 ≠ iter k 210569633 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2538: u = 19 + 2538*32 = 81235, B = 46791442, arrivals 105/105. -/
theorem cell4_arrivals :
    iter 105 46791442 = 1 ∧ iter 105 421122977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46791442 ↔ P 421122977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 11. -/
theorem cell4_meet : iter 95 46791442 = iter 95 421122977 := by
  decide +kernel
/-- Cell 5 at j = 2538: u = 3 + 2538*64 = 162435, B = 93562642, arrivals 71/155. -/
theorem cell5_arrivals :
    iter 71 93562642 = 1 ∧ iter 155 842063777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93562642 ↔ P 842063777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 154, value 2. -/
theorem cell5_meet : iter 154 93562642 = iter 154 842063777 := by
  decide +kernel
/-- Cell 6 at j = 2538: u = 99 + 2538*128 = 324963, B = 187178770, arrivals 107/145. -/
theorem cell6_arrivals :
    iter 107 187178770 = 1 ∧ iter 145 1684608929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187178770 ↔ P 1684608929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 187178770 = iter 144 1684608929 := by
  decide +kernel
/-- Cell 7 at j = 2538: u = 35 + 2538*256 = 649763, B = 374263570, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 374263570 = 1 ∧ iter 73 3368372129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374263570 ↔ P 3368372129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 40, value 395624. -/
theorem cell7_meet : iter 40 374263570 = iter 40 3368372129 := by
  decide +kernel
/-- Cell 8 at j = 2538: u = 419 + 2538*512 = 1299875, B = 748728082, arrivals 193/193. -/
theorem cell8_arrivals :
    iter 193 748728082 = 1 ∧ iter 193 6738552737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748728082 ↔ P 6738552737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 189735797. -/
theorem cell8_meet : iter 21 748728082 = iter 21 6738552737 := by
  decide +kernel
/-- Cell 9 at j = 2538: u = 675 + 2538*1024 = 2599587, B = 1497362194, arrivals 113/124. -/
theorem cell9_arrivals :
    iter 113 1497362194 = 1 ∧ iter 124 13476259745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1497362194 ↔ P 13476259745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1497362194 ≠ iter k 13476259745 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2538: u = 163 + 2538*2048 = 5197987, B = 2994040594, arrivals 168/125. -/
theorem cell10_arrivals :
    iter 168 2994040594 = 1 ∧ iter 125 26946365345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2994040594 ↔ P 26946365345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2994040594 ≠ iter k 26946365345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2538: u = 1187 + 2538*4096 = 10396835, B = 5988577042, arrivals 142/150. -/
theorem cell11_arrivals :
    iter 142 5988577042 = 1 ∧ iter 150 53897193377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5988577042 ↔ P 53897193377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 5988577042 = iter 149 53897193377 := by
  decide +kernel
/-- Cell 12 at j = 2538: u = 7331 + 2538*8192 = 20798627, B = 11980009234, arrivals 159/143. -/
theorem cell12_arrivals :
    iter 159 11980009234 = 1 ∧ iter 143 107820083105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11980009234 ↔ P 107820083105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 11980009234 = iter 158 107820083105 := by
  decide +kernel
/-- Cell 13 at j = 2538: u = 3235 + 2538*16384 = 41585827, B = 23953436434, arrivals 160/160. -/
theorem cell13_arrivals :
    iter 160 23953436434 = 1 ∧ iter 160 215580927905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23953436434 ↔ P 215580927905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 109, value 19316. -/
theorem cell13_meet : iter 109 23953436434 = iter 109 215580927905 := by
  decide +kernel
/-- Cell 14 at j = 2538: u = 11427 + 2538*32768 = 83176611, B = 47909728018, arrivals 180/218. -/
theorem cell14_arrivals :
    iter 180 47909728018 = 1 ∧ iter 218 431187552161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47909728018 ↔ P 431187552161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 47909728018 = iter 217 431187552161 := by
  decide +kernel
/-- Cell 16 at j = 2538: u = 27811 + 2538*131072 = 332688547, B = 191628603154, arrivals 147/220. -/
theorem cell16_arrivals :
    iter 147 191628603154 = 1 ∧ iter 220 1724657428385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191628603154 ↔ P 1724657428385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 191628603154 ≠ iter k 1724657428385 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2538: u = 224419 + 2538*262144 = 665545891, B = 383354433298, arrivals 148/221. -/
theorem cell17_arrivals :
    iter 148 383354433298 = 1 ∧ iter 221 3450189899681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383354433298 ↔ P 3450189899681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 383354433298 ≠ iter k 3450189899681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2538: u = 93347 + 2538*524288 = 1330736291, B = 766504103698, arrivals 314/222. -/
theorem cell18_arrivals :
    iter 314 766504103698 = 1 ∧ iter 222 6898536933281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766504103698 ↔ P 6898536933281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 313, value 2. -/
theorem cell18_meet : iter 313 766504103698 = iter 313 6898536933281 := by
  decide +kernel
/-- Cell 28 at j = 2538: u = 409824419 + 2538*452984832 = 1150085328035, B = 662449148948242, arrivals 319/189. -/
theorem cell28_arrivals :
    iter 319 662449148948242 = 1 ∧ iter 189 5962042340534177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662449148948242 ↔ P 5962042340534177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 318, value 2. -/
theorem cell28_meet : iter 318 662449148948242 = iter 318 5962042340534177 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2538: [2, 3, 9, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11699218 ≠ iter k 105292961 ∧
    iter k 23396626 ≠ iter k 210569633 ∧
    iter k 1497362194 ≠ iter k 13476259745 ∧
    iter k 2994040594 ≠ iter k 26946365345 ∧
    iter k 191628603154 ≠ iter k 1724657428385 ∧
    iter k 383354433298 ≠ iter k 3450189899681 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2538

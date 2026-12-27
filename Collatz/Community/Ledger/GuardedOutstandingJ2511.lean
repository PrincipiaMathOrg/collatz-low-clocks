set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2511.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2511, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2511 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2511.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2511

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










/-- Cell 0 at j = 2511: u = 0 + 2511*2 = 5022, B = 2892754, arrivals 82/120. -/
theorem cell0_arrivals :
    iter 82 2892754 = 1 ∧ iter 120 26034785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2892754 ↔ P 26034785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 2892754 = iter 119 26034785 := by
  decide +kernel
/-- Cell 1 at j = 2511: u = 1 + 2511*4 = 10045, B = 5786002, arrivals 83/178. -/
theorem cell1_arrivals :
    iter 83 5786002 = 1 ∧ iter 178 52074017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5786002 ↔ P 52074017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5786002 ≠ iter k 52074017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2511: u = 7 + 2511*8 = 20095, B = 11574802, arrivals 179/87. -/
theorem cell2_arrivals :
    iter 179 11574802 = 1 ∧ iter 87 104173217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11574802 ↔ P 104173217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 178, value 2. -/
theorem cell2_meet : iter 178 11574802 = iter 178 104173217 := by
  decide +kernel
/-- Cell 3 at j = 2511: u = 11 + 2511*16 = 40187, B = 23147794, arrivals 226/123. -/
theorem cell3_arrivals :
    iter 226 23147794 = 1 ∧ iter 123 208330145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23147794 ↔ P 208330145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23147794 ≠ iter k 208330145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2511: u = 19 + 2511*32 = 80371, B = 46293778, arrivals 86/151. -/
theorem cell4_arrivals :
    iter 86 46293778 = 1 ∧ iter 151 416644001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46293778 ↔ P 416644001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46293778 ≠ iter k 416644001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2511: u = 3 + 2511*64 = 160707, B = 92567314, arrivals 87/125. -/
theorem cell5_arrivals :
    iter 87 92567314 = 1 ∧ iter 125 833105825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92567314 ↔ P 833105825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 92567314 = iter 124 833105825 := by
  decide +kernel
/-- Cell 6 at j = 2511: u = 99 + 2511*128 = 321507, B = 185188114, arrivals 210/118. -/
theorem cell6_arrivals :
    iter 210 185188114 = 1 ∧ iter 118 1666693025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185188114 ↔ P 1666693025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 209, value 2. -/
theorem cell6_meet : iter 209 185188114 = iter 209 1666693025 := by
  decide +kernel
/-- Cell 7 at j = 2511: u = 35 + 2511*256 = 642851, B = 370282258, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 370282258 = 1 ∧ iter 173 3332540321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370282258 ↔ P 3332540321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 83407583. -/
theorem cell7_meet : iter 18 370282258 = iter 18 3332540321 := by
  decide +kernel
/-- Cell 8 at j = 2511: u = 419 + 2511*512 = 1286051, B = 740765458, arrivals 147/231. -/
theorem cell8_arrivals :
    iter 147 740765458 = 1 ∧ iter 231 6666889121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740765458 ↔ P 6666889121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 230, value 2. -/
theorem cell8_meet : iter 230 740765458 = iter 230 6666889121 := by
  decide +kernel
/-- Cell 9 at j = 2511: u = 675 + 2511*1024 = 2571939, B = 1481436946, arrivals 129/156. -/
theorem cell9_arrivals :
    iter 129 1481436946 = 1 ∧ iter 156 13332932513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1481436946 ↔ P 13332932513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1481436946 ≠ iter k 13332932513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2511: u = 163 + 2511*2048 = 5142691, B = 2962190098, arrivals 149/214. -/
theorem cell10_arrivals :
    iter 149 2962190098 = 1 ∧ iter 214 26659710881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2962190098 ↔ P 26659710881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2962190098 ≠ iter k 26659710881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2511: u = 1187 + 2511*4096 = 10286243, B = 5924876050, arrivals 188/188. -/
theorem cell11_arrivals :
    iter 188 5924876050 = 1 ∧ iter 188 53323884449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5924876050 ↔ P 53323884449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 93, value 5303. -/
theorem cell11_meet : iter 93 5924876050 = iter 93 53323884449 := by
  decide +kernel
/-- Cell 12 at j = 2511: u = 7331 + 2511*8192 = 20577443, B = 11852607250, arrivals 151/178. -/
theorem cell12_arrivals :
    iter 151 11852607250 = 1 ∧ iter 178 106673465249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11852607250 ↔ P 106673465249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11852607250 ≠ iter k 106673465249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2511: u = 3235 + 2511*16384 = 41143459, B = 23698632466, arrivals 95/160. -/
theorem cell13_arrivals :
    iter 95 23698632466 = 1 ∧ iter 160 213287692193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23698632466 ↔ P 213287692193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23698632466 ≠ iter k 213287692193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2511: u = 11427 + 2511*32768 = 82291875, B = 47400120082, arrivals 180/180. -/
theorem cell14_arrivals :
    iter 180 47400120082 = 1 ∧ iter 180 426601080737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47400120082 ↔ P 426601080737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 59, value 152366627. -/
theorem cell14_meet : iter 59 47400120082 = iter 59 426601080737 := by
  decide +kernel
/-- Cell 16 at j = 2511: u = 27811 + 2511*131072 = 329149603, B = 189590171410, arrivals 155/182. -/
theorem cell16_arrivals :
    iter 155 189590171410 = 1 ∧ iter 182 1706311542689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189590171410 ↔ P 1706311542689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 189590171410 ≠ iter k 1706311542689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2511: u = 224419 + 2511*262144 = 658468003, B = 379277569810, arrivals 167/194. -/
theorem cell17_arrivals :
    iter 167 379277569810 = 1 ∧ iter 194 3413498128289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379277569810 ↔ P 3413498128289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 379277569810 ≠ iter k 3413498128289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2511: u = 93347 + 2511*524288 = 1316580515, B = 758350376722, arrivals 165/165. -/
theorem cell18_arrivals :
    iter 165 758350376722 = 1 ∧ iter 165 6825153390497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758350376722 ↔ P 6825153390497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 114, value 2126. -/
theorem cell18_meet : iter 114 758350376722 = iter 114 6825153390497 := by
  decide +kernel
/-- Cell 28 at j = 2511: u = 409824419 + 2511*452984832 = 1137854737571, B = 655404328840978, arrivals 208/208. -/
theorem cell28_arrivals :
    iter 208 655404328840978 = 1 ∧ iter 208 5898638959568801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655404328840978 ↔ P 5898638959568801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 64950813515. -/
theorem cell28_meet : iter 45 655404328840978 = iter 45 5898638959568801 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2511: [1, 3, 4, 9, 10, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5786002 ≠ iter k 52074017 ∧
    iter k 23147794 ≠ iter k 208330145 ∧
    iter k 46293778 ≠ iter k 416644001 ∧
    iter k 1481436946 ≠ iter k 13332932513 ∧
    iter k 2962190098 ≠ iter k 26659710881 ∧
    iter k 11852607250 ≠ iter k 106673465249 ∧
    iter k 23698632466 ≠ iter k 213287692193 ∧
    iter k 189590171410 ≠ iter k 1706311542689 ∧
    iter k 379277569810 ≠ iter k 3413498128289 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2511

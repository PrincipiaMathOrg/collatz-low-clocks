set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 689.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 689, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 689 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 689.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ689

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










/-- Cell 0 at j = 689: u = 0 + 689*2 = 1378, B = 793810, arrivals 99/153. -/
theorem cell0_arrivals :
    iter 99 793810 = 1 ∧ iter 153 7144289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793810 ↔ P 7144289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 2. -/
theorem cell0_meet : iter 152 793810 = iter 152 7144289 := by
  decide +kernel
/-- Cell 1 at j = 689: u = 1 + 689*4 = 2757, B = 1588114, arrivals 54/127. -/
theorem cell1_arrivals :
    iter 54 1588114 = 1 ∧ iter 127 14293025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1588114 ↔ P 14293025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1588114 ≠ iter k 14293025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 689: u = 7 + 689*8 = 5519, B = 3179026, arrivals 71/71. -/
theorem cell2_arrivals :
    iter 71 3179026 = 1 ∧ iter 71 28611233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3179026 ↔ P 28611233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 48, value 1064. -/
theorem cell2_meet : iter 48 3179026 = iter 48 28611233 := by
  decide +kernel
/-- Cell 3 at j = 689: u = 11 + 689*16 = 11035, B = 6356242, arrivals 129/121. -/
theorem cell3_arrivals :
    iter 129 6356242 = 1 ∧ iter 121 57206177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6356242 ↔ P 57206177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 2. -/
theorem cell3_meet : iter 128 6356242 = iter 128 57206177 := by
  decide +kernel
/-- Cell 4 at j = 689: u = 19 + 689*32 = 22067, B = 12710674, arrivals 57/103. -/
theorem cell4_arrivals :
    iter 57 12710674 = 1 ∧ iter 103 114396065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12710674 ↔ P 114396065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 102, value 2. -/
theorem cell4_meet : iter 102 12710674 = iter 102 114396065 := by
  decide +kernel
/-- Cell 5 at j = 689: u = 3 + 689*64 = 44099, B = 25401106, arrivals 120/177. -/
theorem cell5_arrivals :
    iter 120 25401106 = 1 ∧ iter 177 228609953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25401106 ↔ P 228609953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 25401106 ≠ iter k 228609953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 689: u = 99 + 689*128 = 88291, B = 50855698, arrivals 113/197. -/
theorem cell6_arrivals :
    iter 113 50855698 = 1 ∧ iter 197 457701281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50855698 ↔ P 457701281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 196, value 2. -/
theorem cell6_meet : iter 196 50855698 = iter 196 457701281 := by
  decide +kernel
/-- Cell 7 at j = 689: u = 35 + 689*256 = 176419, B = 101617426, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 101617426 = 1 ∧ iter 171 914556833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101617426 ↔ P 914556833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 15259826. -/
theorem cell7_meet : iter 17 101617426 = iter 17 914556833 := by
  decide +kernel
/-- Cell 8 at j = 689: u = 419 + 689*512 = 353187, B = 203435794, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 203435794 = 1 ∧ iter 107 1830922145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203435794 ↔ P 1830922145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 17184278. -/
theorem cell8_meet : iter 21 203435794 = iter 21 1830922145 := by
  decide +kernel
/-- Cell 9 at j = 689: u = 675 + 689*1024 = 706211, B = 406777618, arrivals 181/181. -/
theorem cell9_arrivals :
    iter 181 406777618 = 1 ∧ iter 181 3660998561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406777618 ↔ P 3660998561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 17180309. -/
theorem cell9_meet : iter 22 406777618 = iter 22 3660998561 := by
  decide +kernel
/-- Cell 10 at j = 689: u = 163 + 689*2048 = 1411235, B = 812871442, arrivals 125/239. -/
theorem cell10_arrivals :
    iter 125 812871442 = 1 ∧ iter 239 7315842977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812871442 ↔ P 7315842977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 238, value 2. -/
theorem cell10_meet : iter 238 812871442 = iter 238 7315842977 := by
  decide +kernel
/-- Cell 11 at j = 689: u = 1187 + 689*4096 = 2823331, B = 1626238738, arrivals 183/183. -/
theorem cell11_arrivals :
    iter 183 1626238738 = 1 ∧ iter 183 14636148641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1626238738 ↔ P 14636148641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 78324185. -/
theorem cell11_meet : iter 44 1626238738 = iter 44 14636148641 := by
  decide +kernel
/-- Cell 12 at j = 689: u = 7331 + 689*8192 = 5651619, B = 3255332626, arrivals 130/165. -/
theorem cell12_arrivals :
    iter 130 3255332626 = 1 ∧ iter 165 29297993633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3255332626 ↔ P 29297993633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3255332626 ≠ iter k 29297993633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 689: u = 3235 + 689*16384 = 11291811, B = 6504083218, arrivals 128/185. -/
theorem cell13_arrivals :
    iter 128 6504083218 = 1 ∧ iter 185 58536748961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6504083218 ↔ P 58536748961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6504083218 ≠ iter k 58536748961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 689: u = 11427 + 689*32768 = 22588579, B = 13011021586, arrivals 113/243. -/
theorem cell14_arrivals :
    iter 113 13011021586 = 1 ∧ iter 243 117099194273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13011021586 ↔ P 117099194273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 242, value 2. -/
theorem cell14_meet : iter 242 13011021586 = iter 242 117099194273 := by
  decide +kernel
/-- Cell 16 at j = 689: u = 27811 + 689*131072 = 90336419, B = 52033777426, arrivals 169/188. -/
theorem cell16_arrivals :
    iter 169 52033777426 = 1 ∧ iter 188 468303996833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52033777426 ↔ P 468303996833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 52033777426 ≠ iter k 468303996833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 689: u = 224419 + 689*262144 = 180841635, B = 104164781842, arrivals 113/197. -/
theorem cell17_arrivals :
    iter 113 104164781842 = 1 ∧ iter 197 937483036577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104164781842 ↔ P 937483036577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 104164781842 = iter 196 937483036577 := by
  decide +kernel
/-- Cell 18 at j = 689: u = 93347 + 689*524288 = 361327779, B = 208124800786, arrivals 209/209. -/
theorem cell18_arrivals :
    iter 209 208124800786 = 1 ∧ iter 209 1873123207073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208124800786 ↔ P 1873123207073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 26103827. -/
theorem cell18_meet : iter 51 208124800786 = iter 51 1873123207073 := by
  decide +kernel
/-- Cell 28 at j = 689: u = 409824419 + 689*452984832 = 312516373667, B = 180009431232274, arrivals 317/317. -/
theorem cell28_arrivals :
    iter 317 180009431232274 = 1 ∧ iter 317 1620084881090465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180009431232274 ↔ P 1620084881090465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 63427561940. -/
theorem cell28_meet : iter 40 180009431232274 = iter 40 1620084881090465 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 689: [1, 5, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1588114 ≠ iter k 14293025 ∧
    iter k 25401106 ≠ iter k 228609953 ∧
    iter k 3255332626 ≠ iter k 29297993633 ∧
    iter k 6504083218 ≠ iter k 58536748961 ∧
    iter k 52033777426 ≠ iter k 468303996833 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ689

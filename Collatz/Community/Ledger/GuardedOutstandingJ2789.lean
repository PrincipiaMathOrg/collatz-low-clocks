set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2789.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2789, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2789 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2789.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2789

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










/-- Cell 0 at j = 2789: u = 0 + 2789*2 = 5578, B = 3213010, arrivals 90/98. -/
theorem cell0_arrivals :
    iter 90 3213010 = 1 ∧ iter 98 28917089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3213010 ↔ P 28917089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 3213010 = iter 97 28917089 := by
  decide +kernel
/-- Cell 1 at j = 2789: u = 1 + 2789*4 = 11157, B = 6426514, arrivals 91/83. -/
theorem cell1_arrivals :
    iter 91 6426514 = 1 ∧ iter 83 57838625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6426514 ↔ P 57838625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 2. -/
theorem cell1_meet : iter 90 6426514 = iter 90 57838625 := by
  decide +kernel
/-- Cell 2 at j = 2789: u = 7 + 2789*8 = 22319, B = 12855826, arrivals 92/138. -/
theorem cell2_arrivals :
    iter 92 12855826 = 1 ∧ iter 138 115702433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12855826 ↔ P 115702433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 12855826 = iter 137 115702433 := by
  decide +kernel
/-- Cell 3 at j = 2789: u = 11 + 2789*16 = 44635, B = 25709842, arrivals 139/93. -/
theorem cell3_arrivals :
    iter 139 25709842 = 1 ∧ iter 93 231388577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25709842 ↔ P 231388577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 25709842 = iter 138 231388577 := by
  decide +kernel
/-- Cell 4 at j = 2789: u = 19 + 2789*32 = 89267, B = 51417874, arrivals 170/94. -/
theorem cell4_arrivals :
    iter 170 51417874 = 1 ∧ iter 94 462760865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51417874 ↔ P 462760865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 51417874 = iter 169 462760865 := by
  decide +kernel
/-- Cell 5 at j = 2789: u = 3 + 2789*64 = 178499, B = 102815506, arrivals 282/152. -/
theorem cell5_arrivals :
    iter 282 102815506 = 1 ∧ iter 152 925339553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102815506 ↔ P 925339553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 281, value 2. -/
theorem cell5_meet : iter 281 102815506 = iter 281 925339553 := by
  decide +kernel
/-- Cell 6 at j = 2789: u = 99 + 2789*128 = 357091, B = 205684498, arrivals 88/161. -/
theorem cell6_arrivals :
    iter 88 205684498 = 1 ∧ iter 161 1851160481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205684498 ↔ P 1851160481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 205684498 ≠ iter k 1851160481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2789: u = 35 + 2789*256 = 714019, B = 411275026, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 411275026 = 1 ∧ iter 143 3701475233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411275026 ↔ P 3701475233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 19541540. -/
theorem cell7_meet : iter 25 411275026 = iter 25 3701475233 := by
  decide +kernel
/-- Cell 8 at j = 2789: u = 419 + 2789*512 = 1428387, B = 822750994, arrivals 74/74. -/
theorem cell8_arrivals :
    iter 74 822750994 = 1 ∧ iter 74 7404758945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822750994 ↔ P 7404758945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 21989603. -/
theorem cell8_meet : iter 29 822750994 = iter 29 7404758945 := by
  decide +kernel
/-- Cell 9 at j = 2789: u = 675 + 2789*1024 = 2856611, B = 1645408018, arrivals 99/202. -/
theorem cell9_arrivals :
    iter 99 1645408018 = 1 ∧ iter 202 14808672161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1645408018 ↔ P 14808672161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1645408018 ≠ iter k 14808672161 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2789: u = 163 + 2789*2048 = 5712035, B = 3290132242, arrivals 108/195. -/
theorem cell10_arrivals :
    iter 108 3290132242 = 1 ∧ iter 195 29611190177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3290132242 ↔ P 29611190177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3290132242 ≠ iter k 29611190177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2789: u = 1187 + 2789*4096 = 11424931, B = 6580760338, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6580760338 = 1 ∧ iter 185 59226843041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6580760338 ↔ P 59226843041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 222602519. -/
theorem cell11_meet : iter 35 6580760338 = iter 35 59226843041 := by
  decide +kernel
/-- Cell 12 at j = 2789: u = 7331 + 2789*8192 = 22854819, B = 13164375826, arrivals 167/232. -/
theorem cell12_arrivals :
    iter 167 13164375826 = 1 ∧ iter 232 118479382433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13164375826 ↔ P 118479382433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13164375826 ≠ iter k 118479382433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2789: u = 3235 + 2789*16384 = 45698211, B = 26322169618, arrivals 103/206. -/
theorem cell13_arrivals :
    iter 103 26322169618 = 1 ∧ iter 206 236899526561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26322169618 ↔ P 236899526561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26322169618 ≠ iter k 236899526561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2789: u = 11427 + 2789*32768 = 91401379, B = 52647194386, arrivals 150/150. -/
theorem cell14_arrivals :
    iter 150 52647194386 = 1 ∧ iter 150 473824749473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52647194386 ↔ P 473824749473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 11739053. -/
theorem cell14_meet : iter 47 52647194386 = iter 47 473824749473 := by
  decide +kernel
/-- Cell 16 at j = 2789: u = 27811 + 2789*131072 = 365587619, B = 210578468626, arrivals 106/190. -/
theorem cell16_arrivals :
    iter 106 210578468626 = 1 ∧ iter 190 1895206217633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210578468626 ↔ P 1895206217633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 210578468626 = iter 189 1895206217633 := by
  decide +kernel
/-- Cell 17 at j = 2789: u = 224419 + 2789*262144 = 731344035, B = 421254164242, arrivals 210/180. -/
theorem cell17_arrivals :
    iter 210 421254164242 = 1 ∧ iter 180 3791287478177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421254164242 ↔ P 3791287478177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 421254164242 = iter 209 3791287478177 := by
  decide +kernel
/-- Cell 18 at j = 2789: u = 93347 + 2789*524288 = 1462332579, B = 842303565586, arrivals 165/184. -/
theorem cell18_arrivals :
    iter 165 842303565586 = 1 ∧ iter 184 7580732090273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842303565586 ↔ P 7580732090273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 842303565586 ≠ iter k 7580732090273 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2789: u = 409824419 + 2789*452984832 = 1263784520867, B = 727939884019474, arrivals 178/178. -/
theorem cell28_arrivals :
    iter 178 727939884019474 = 1 ∧ iter 178 6551458956175265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727939884019474 ↔ P 6551458956175265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 92, value 5361761. -/
theorem cell28_meet : iter 92 727939884019474 = iter 92 6551458956175265 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2789: [6, 9, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 205684498 ≠ iter k 1851160481 ∧
    iter k 1645408018 ≠ iter k 14808672161 ∧
    iter k 3290132242 ≠ iter k 29611190177 ∧
    iter k 13164375826 ≠ iter k 118479382433 ∧
    iter k 26322169618 ≠ iter k 236899526561 ∧
    iter k 842303565586 ≠ iter k 7580732090273 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2789

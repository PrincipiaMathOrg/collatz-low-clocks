set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 662.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 662, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 662 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 662.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ662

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










/-- Cell 0 at j = 662: u = 0 + 662*2 = 1324, B = 762706, arrivals 183/156. -/
theorem cell0_arrivals :
    iter 183 762706 = 1 ∧ iter 156 6864353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762706 ↔ P 6864353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 762706 ≠ iter k 6864353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 662: u = 1 + 662*4 = 2649, B = 1525906, arrivals 81/146. -/
theorem cell1_arrivals :
    iter 81 1525906 = 1 ∧ iter 146 13733153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1525906 ↔ P 13733153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1525906 ≠ iter k 13733153 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 662: u = 7 + 662*8 = 5303, B = 3054610, arrivals 44/128. -/
theorem cell2_arrivals :
    iter 44 3054610 = 1 ∧ iter 128 27491489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3054610 ↔ P 27491489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 3054610 = iter 127 27491489 := by
  decide +kernel
/-- Cell 3 at j = 662: u = 11 + 662*16 = 10603, B = 6107410, arrivals 129/232. -/
theorem cell3_arrivals :
    iter 129 6107410 = 1 ∧ iter 232 54966689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6107410 ↔ P 54966689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6107410 ≠ iter k 54966689 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 662: u = 19 + 662*32 = 21203, B = 12213010, arrivals 84/168. -/
theorem cell4_arrivals :
    iter 84 12213010 = 1 ∧ iter 168 109917089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12213010 ↔ P 109917089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 167, value 2. -/
theorem cell4_meet : iter 167 12213010 = iter 167 109917089 := by
  decide +kernel
/-- Cell 5 at j = 662: u = 3 + 662*64 = 42371, B = 24405778, arrivals 77/85. -/
theorem cell5_arrivals :
    iter 77 24405778 = 1 ∧ iter 85 219652001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24405778 ↔ P 219652001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 84, value 2. -/
theorem cell5_meet : iter 84 24405778 = iter 84 219652001 := by
  decide +kernel
/-- Cell 6 at j = 662: u = 99 + 662*128 = 84835, B = 48865042, arrivals 178/151. -/
theorem cell6_arrivals :
    iter 178 48865042 = 1 ∧ iter 151 439785377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48865042 ↔ P 439785377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 48865042 ≠ iter k 439785377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 662: u = 35 + 662*256 = 169507, B = 97636114, arrivals 163/79. -/
theorem cell7_arrivals :
    iter 163 97636114 = 1 ∧ iter 79 878725025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97636114 ↔ P 878725025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 162, value 2. -/
theorem cell7_meet : iter 162 97636114 = iter 162 878725025 := by
  decide +kernel
/-- Cell 8 at j = 662: u = 419 + 662*512 = 339363, B = 195473170, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 195473170 = 1 ∧ iter 88 1759258529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195473170 ↔ P 1759258529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 1741466. -/
theorem cell8_meet : iter 29 195473170 = iter 29 1759258529 := by
  decide +kernel
/-- Cell 9 at j = 662: u = 675 + 662*1024 = 678563, B = 390852370, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 390852370 = 1 ∧ iter 135 3517671329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390852370 ↔ P 3517671329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 6610538. -/
theorem cell9_meet : iter 36 390852370 = iter 36 3517671329 := by
  decide +kernel
/-- Cell 10 at j = 662: u = 163 + 662*2048 = 1355939, B = 781020946, arrivals 174/166. -/
theorem cell10_arrivals :
    iter 174 781020946 = 1 ∧ iter 166 7029188513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781020946 ↔ P 7029188513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 781020946 = iter 173 7029188513 := by
  decide +kernel
/-- Cell 11 at j = 662: u = 1187 + 662*4096 = 2712739, B = 1562537746, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 1562537746 = 1 ∧ iter 137 14062839713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1562537746 ↔ P 14062839713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 9280406. -/
theorem cell11_meet : iter 28 1562537746 = iter 28 14062839713 := by
  decide +kernel
/-- Cell 12 at j = 662: u = 7331 + 662*8192 = 5430435, B = 3127930642, arrivals 157/168. -/
theorem cell12_arrivals :
    iter 157 3127930642 = 1 ∧ iter 168 28151375777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3127930642 ↔ P 28151375777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3127930642 ≠ iter k 28151375777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 662: u = 3235 + 662*16384 = 10849443, B = 6249279250, arrivals 101/166. -/
theorem cell13_arrivals :
    iter 101 6249279250 = 1 ∧ iter 166 56243513249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6249279250 ↔ P 56243513249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6249279250 ≠ iter k 56243513249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 662: u = 11427 + 662*32768 = 21703843, B = 12501413650, arrivals 197/197. -/
theorem cell14_arrivals :
    iter 197 12501413650 = 1 ∧ iter 197 112512722849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12501413650 ↔ P 112512722849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 119, value 21530. -/
theorem cell14_meet : iter 119 12501413650 = iter 119 112512722849 := by
  decide +kernel
/-- Cell 16 at j = 662: u = 27811 + 662*131072 = 86797475, B = 49995345682, arrivals 142/229. -/
theorem cell16_arrivals :
    iter 142 49995345682 = 1 ∧ iter 229 449958111137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49995345682 ↔ P 449958111137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 49995345682 ≠ iter k 449958111137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 662: u = 224419 + 662*262144 = 173763747, B = 100087918354, arrivals 124/124. -/
theorem cell17_arrivals :
    iter 124 100087918354 = 1 ∧ iter 124 900791265185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100087918354 ↔ P 900791265185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 62, value 1489493. -/
theorem cell17_meet : iter 62 100087918354 = iter 62 900791265185 := by
  decide +kernel
/-- Cell 18 at j = 662: u = 93347 + 662*524288 = 347172003, B = 199971073810, arrivals 106/174. -/
theorem cell18_arrivals :
    iter 106 199971073810 = 1 ∧ iter 174 1799739664289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199971073810 ↔ P 1799739664289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 199971073810 = iter 173 1799739664289 := by
  decide +kernel
/-- Cell 28 at j = 662: u = 409824419 + 662*452984832 = 300285783203, B = 172964611125010, arrivals 225/271. -/
theorem cell28_arrivals :
    iter 225 172964611125010 = 1 ∧ iter 271 1556681500125089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172964611125010 ↔ P 1556681500125089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 172964611125010 = iter 270 1556681500125089 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 662: [0, 1, 3, 6, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 762706 ≠ iter k 6864353 ∧
    iter k 1525906 ≠ iter k 13733153 ∧
    iter k 6107410 ≠ iter k 54966689 ∧
    iter k 48865042 ≠ iter k 439785377 ∧
    iter k 3127930642 ≠ iter k 28151375777 ∧
    iter k 6249279250 ≠ iter k 56243513249 ∧
    iter k 49995345682 ≠ iter k 449958111137 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ662

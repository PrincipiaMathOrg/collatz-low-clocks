set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1850.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1850, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1850 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1850.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1850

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










/-- Cell 0 at j = 1850: u = 0 + 1850*2 = 3700, B = 2131282, arrivals 99/194. -/
theorem cell0_arrivals :
    iter 99 2131282 = 1 ∧ iter 194 19181537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2131282 ↔ P 19181537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2131282 ≠ iter k 19181537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1850: u = 1 + 1850*4 = 7401, B = 4263058, arrivals 73/138. -/
theorem cell1_arrivals :
    iter 73 4263058 = 1 ∧ iter 138 38367521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4263058 ↔ P 38367521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4263058 ≠ iter k 38367521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1850: u = 7 + 1850*8 = 14807, B = 8528914, arrivals 101/153. -/
theorem cell2_arrivals :
    iter 101 8528914 = 1 ∧ iter 153 76760225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8528914 ↔ P 76760225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 152, value 2. -/
theorem cell2_meet : iter 152 8528914 = iter 152 76760225 := by
  decide +kernel
/-- Cell 3 at j = 1850: u = 11 + 1850*16 = 29611, B = 17056018, arrivals 102/159. -/
theorem cell3_arrivals :
    iter 102 17056018 = 1 ∧ iter 159 153504161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17056018 ↔ P 153504161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17056018 ≠ iter k 153504161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1850: u = 19 + 1850*32 = 59219, B = 34110226, arrivals 71/87. -/
theorem cell4_arrivals :
    iter 71 34110226 = 1 ∧ iter 87 306992033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34110226 ↔ P 306992033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 86, value 2. -/
theorem cell4_meet : iter 86 34110226 = iter 86 306992033 := by
  decide +kernel
/-- Cell 5 at j = 1850: u = 3 + 1850*64 = 118403, B = 68200210, arrivals 153/115. -/
theorem cell5_arrivals :
    iter 153 68200210 = 1 ∧ iter 115 613801889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68200210 ↔ P 613801889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 68200210 = iter 152 613801889 := by
  decide +kernel
/-- Cell 6 at j = 1850: u = 99 + 1850*128 = 236899, B = 136453906, arrivals 105/181. -/
theorem cell6_arrivals :
    iter 105 136453906 = 1 ∧ iter 181 1228085153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136453906 ↔ P 1228085153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 180, value 2. -/
theorem cell6_meet : iter 180 136453906 = iter 180 1228085153 := by
  decide +kernel
/-- Cell 7 at j = 1850: u = 35 + 1850*256 = 473635, B = 272813842, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 272813842 = 1 ∧ iter 117 2455324577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272813842 ↔ P 2455324577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 77, value 592616. -/
theorem cell7_meet : iter 77 272813842 = iter 77 2455324577 := by
  decide +kernel
/-- Cell 8 at j = 1850: u = 419 + 1850*512 = 947619, B = 545828626, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 545828626 = 1 ∧ iter 107 4912457633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545828626 ↔ P 4912457633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 59, value 194951. -/
theorem cell8_meet : iter 59 545828626 = iter 59 4912457633 := by
  decide +kernel
/-- Cell 9 at j = 1850: u = 675 + 1850*1024 = 1895075, B = 1091563282, arrivals 108/176. -/
theorem cell9_arrivals :
    iter 108 1091563282 = 1 ∧ iter 176 9824069537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091563282 ↔ P 9824069537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 175, value 2. -/
theorem cell9_meet : iter 175 1091563282 = iter 175 9824069537 := by
  decide +kernel
/-- Cell 10 at j = 1850: u = 163 + 1850*2048 = 3788963, B = 2182442770, arrivals 161/109. -/
theorem cell10_arrivals :
    iter 161 2182442770 = 1 ∧ iter 109 19641984929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2182442770 ↔ P 19641984929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 160, value 2. -/
theorem cell10_meet : iter 160 2182442770 = iter 160 19641984929 := by
  decide +kernel
/-- Cell 11 at j = 1850: u = 1187 + 1850*4096 = 7578787, B = 4365381394, arrivals 251/110. -/
theorem cell11_arrivals :
    iter 251 4365381394 = 1 ∧ iter 110 39288432545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4365381394 ↔ P 39288432545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4365381394 ≠ iter k 39288432545 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1850: u = 7331 + 1850*8192 = 15162531, B = 8733617938, arrivals 95/111. -/
theorem cell12_arrivals :
    iter 95 8733617938 = 1 ∧ iter 111 78602561441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8733617938 ↔ P 78602561441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 110, value 2. -/
theorem cell12_meet : iter 110 8733617938 = iter 110 78602561441 := by
  decide +kernel
/-- Cell 13 at j = 1850: u = 3235 + 1850*16384 = 30313635, B = 17460653842, arrivals 164/253. -/
theorem cell13_arrivals :
    iter 164 17460653842 = 1 ∧ iter 253 157145884577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17460653842 ↔ P 157145884577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17460653842 ≠ iter k 157145884577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1850: u = 11427 + 1850*32768 = 60632227, B = 34924162834, arrivals 254/254. -/
theorem cell14_arrivals :
    iter 254 34924162834 = 1 ∧ iter 254 314317465505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34924162834 ↔ P 314317465505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 1231967. -/
theorem cell14_meet : iter 56 34924162834 = iter 56 314317465505 := by
  decide +kernel
/-- Cell 16 at j = 1850: u = 27811 + 1850*131072 = 242511011, B = 139686342418, arrivals 164/115. -/
theorem cell16_arrivals :
    iter 164 139686342418 = 1 ∧ iter 115 1257177081761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139686342418 ↔ P 1257177081761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 139686342418 ≠ iter k 1257177081761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1850: u = 224419 + 1850*262144 = 485190819, B = 279469911826, arrivals 116/168. -/
theorem cell17_arrivals :
    iter 116 279469911826 = 1 ∧ iter 168 2515229206433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279469911826 ↔ P 2515229206433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2. -/
theorem cell17_meet : iter 167 279469911826 = iter 167 2515229206433 := by
  decide +kernel
/-- Cell 18 at j = 1850: u = 93347 + 1850*524288 = 970026147, B = 558735060754, arrivals 277/277. -/
theorem cell18_arrivals :
    iter 277 558735060754 = 1 ∧ iter 277 5028615546785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558735060754 ↔ P 5028615546785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 630708626. -/
theorem cell18_meet : iter 51 558735060754 = iter 51 5028615546785 := by
  decide +kernel
/-- Cell 28 at j = 1850: u = 409824419 + 1850*452984832 = 838431763619, B = 482936695844626, arrivals 160/431. -/
theorem cell28_arrivals :
    iter 160 482936695844626 = 1 ∧ iter 431 4346430262601633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482936695844626 ↔ P 4346430262601633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 482936695844626 ≠ iter k 4346430262601633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1850: [0, 1, 3, 11, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2131282 ≠ iter k 19181537 ∧
    iter k 4263058 ≠ iter k 38367521 ∧
    iter k 17056018 ≠ iter k 153504161 ∧
    iter k 4365381394 ≠ iter k 39288432545 ∧
    iter k 17460653842 ≠ iter k 157145884577 ∧
    iter k 139686342418 ≠ iter k 1257177081761 ∧
    iter k 482936695844626 ≠ iter k 4346430262601633 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1850

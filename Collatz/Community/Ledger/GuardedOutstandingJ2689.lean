set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2689.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2689, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2689 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2689.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2689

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










/-- Cell 0 at j = 2689: u = 0 + 2689*2 = 5378, B = 3097810, arrivals 63/166. -/
theorem cell0_arrivals :
    iter 63 3097810 = 1 ∧ iter 166 27880289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3097810 ↔ P 27880289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3097810 ≠ iter k 27880289 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2689: u = 1 + 2689*4 = 10757, B = 6196114, arrivals 72/75. -/
theorem cell1_arrivals :
    iter 72 6196114 = 1 ∧ iter 75 55765025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6196114 ↔ P 55765025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6196114 ≠ iter k 55765025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2689: u = 7 + 2689*8 = 21519, B = 12395026, arrivals 130/176. -/
theorem cell2_arrivals :
    iter 130 12395026 = 1 ∧ iter 176 111555233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12395026 ↔ P 111555233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 12395026 = iter 175 111555233 := by
  decide +kernel
/-- Cell 3 at j = 2689: u = 11 + 2689*16 = 43035, B = 24788242, arrivals 215/215. -/
theorem cell3_arrivals :
    iter 215 24788242 = 1 ∧ iter 215 223094177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24788242 ↔ P 223094177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 4471967. -/
theorem cell3_meet : iter 31 24788242 = iter 31 223094177 := by
  decide +kernel
/-- Cell 4 at j = 2689: u = 19 + 2689*32 = 86067, B = 49574674, arrivals 216/143. -/
theorem cell4_arrivals :
    iter 216 49574674 = 1 ∧ iter 143 446172065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49574674 ↔ P 446172065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49574674 ≠ iter k 446172065 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2689: u = 3 + 2689*64 = 172099, B = 99129106, arrivals 125/255. -/
theorem cell5_arrivals :
    iter 125 99129106 = 1 ∧ iter 255 892161953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99129106 ↔ P 892161953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 254, value 2. -/
theorem cell5_meet : iter 254 99129106 = iter 254 892161953 := by
  decide +kernel
/-- Cell 6 at j = 2689: u = 99 + 2689*128 = 344291, B = 198311698, arrivals 172/126. -/
theorem cell6_arrivals :
    iter 172 198311698 = 1 ∧ iter 126 1784805281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198311698 ↔ P 1784805281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 198311698 = iter 171 1784805281 := by
  decide +kernel
/-- Cell 7 at j = 2689: u = 35 + 2689*256 = 688419, B = 396529426, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 396529426 = 1 ∧ iter 116 3568764833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396529426 ↔ P 3568764833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 59546576. -/
theorem cell7_meet : iter 17 396529426 = iter 17 3568764833 := by
  decide +kernel
/-- Cell 8 at j = 2689: u = 419 + 2689*512 = 1377187, B = 793259794, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 793259794 = 1 ∧ iter 117 7139338145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793259794 ↔ P 7139338145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 508833434. -/
theorem cell8_meet : iter 26 793259794 = iter 26 7139338145 := by
  decide +kernel
/-- Cell 9 at j = 2689: u = 675 + 2689*1024 = 2754211, B = 1586425618, arrivals 194/99. -/
theorem cell9_arrivals :
    iter 194 1586425618 = 1 ∧ iter 99 14277830561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1586425618 ↔ P 14277830561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1586425618 ≠ iter k 14277830561 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2689: u = 163 + 2689*2048 = 5507235, B = 3172167442, arrivals 130/81. -/
theorem cell10_arrivals :
    iter 130 3172167442 = 1 ∧ iter 81 28549506977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3172167442 ↔ P 28549506977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3172167442 ≠ iter k 28549506977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2689: u = 1187 + 2689*4096 = 11015331, B = 6344830738, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 6344830738 = 1 ∧ iter 101 57103476641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6344830738 ↔ P 57103476641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 45271811. -/
theorem cell11_meet : iter 42 6344830738 = iter 42 57103476641 := by
  decide +kernel
/-- Cell 12 at j = 2689: u = 7331 + 2689*8192 = 22035619, B = 12692516626, arrivals 140/159. -/
theorem cell12_arrivals :
    iter 140 12692516626 = 1 ∧ iter 159 114232649633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12692516626 ↔ P 114232649633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12692516626 ≠ iter k 114232649633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2689: u = 3235 + 2689*16384 = 44059811, B = 25378451218, arrivals 160/309. -/
theorem cell13_arrivals :
    iter 160 25378451218 = 1 ∧ iter 309 228406060961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25378451218 ↔ P 228406060961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25378451218 ≠ iter k 228406060961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2689: u = 11427 + 2689*32768 = 88124579, B = 50759757586, arrivals 123/88. -/
theorem cell14_arrivals :
    iter 123 50759757586 = 1 ∧ iter 88 456837818273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50759757586 ↔ P 456837818273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50759757586 ≠ iter k 456837818273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2689: u = 27811 + 2689*131072 = 352480419, B = 203028721426, arrivals 182/201. -/
theorem cell16_arrivals :
    iter 182 203028721426 = 1 ∧ iter 201 1827258492833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203028721426 ↔ P 1827258492833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 203028721426 ≠ iter k 1827258492833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2689: u = 224419 + 2689*262144 = 705129635, B = 406154669842, arrivals 191/137. -/
theorem cell17_arrivals :
    iter 191 406154669842 = 1 ∧ iter 137 3655392028577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406154669842 ↔ P 3655392028577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 406154669842 = iter 190 3655392028577 := by
  decide +kernel
/-- Cell 18 at j = 2689: u = 93347 + 2689*524288 = 1409903779, B = 812104576786, arrivals 184/184. -/
theorem cell18_arrivals :
    iter 184 812104576786 = 1 ∧ iter 184 7308941191073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812104576786 ↔ P 7308941191073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 80, value 907445. -/
theorem cell18_meet : iter 80 812104576786 = iter 80 7308941191073 := by
  decide +kernel
/-- Cell 28 at j = 2689: u = 409824419 + 2689*452984832 = 1218486037667, B = 701847957696274, arrivals 235/216. -/
theorem cell28_arrivals :
    iter 235 701847957696274 = 1 ∧ iter 216 6316631619266465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701847957696274 ↔ P 6316631619266465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 701847957696274 ≠ iter k 6316631619266465 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2689: [0, 1, 4, 9, 10, 12, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3097810 ≠ iter k 27880289 ∧
    iter k 6196114 ≠ iter k 55765025 ∧
    iter k 49574674 ≠ iter k 446172065 ∧
    iter k 1586425618 ≠ iter k 14277830561 ∧
    iter k 3172167442 ≠ iter k 28549506977 ∧
    iter k 12692516626 ≠ iter k 114232649633 ∧
    iter k 25378451218 ≠ iter k 228406060961 ∧
    iter k 50759757586 ≠ iter k 456837818273 ∧
    iter k 203028721426 ≠ iter k 1827258492833 ∧
    iter k 701847957696274 ≠ iter k 6316631619266465 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2689

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 668.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 668, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 668 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 668.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ668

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










/-- Cell 0 at j = 668: u = 0 + 668*2 = 1336, B = 769618, arrivals 37/126. -/
theorem cell0_arrivals :
    iter 37 769618 = 1 ∧ iter 126 6926561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769618 ↔ P 6926561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 769618 ≠ iter k 6926561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 668: u = 1 + 668*4 = 2673, B = 1539730, arrivals 89/146. -/
theorem cell1_arrivals :
    iter 89 1539730 = 1 ∧ iter 146 13857569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1539730 ↔ P 13857569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1539730 ≠ iter k 13857569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 668: u = 7 + 668*8 = 5351, B = 3082258, arrivals 128/139. -/
theorem cell2_arrivals :
    iter 128 3082258 = 1 ∧ iter 139 27740321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3082258 ↔ P 27740321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3082258 ≠ iter k 27740321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 668: u = 11 + 668*16 = 10699, B = 6162706, arrivals 91/186. -/
theorem cell3_arrivals :
    iter 91 6162706 = 1 ∧ iter 186 55464353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6162706 ↔ P 55464353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6162706 ≠ iter k 55464353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 668: u = 19 + 668*32 = 21395, B = 12323602, arrivals 130/149. -/
theorem cell4_arrivals :
    iter 130 12323602 = 1 ∧ iter 149 110912417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12323602 ↔ P 110912417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12323602 ≠ iter k 110912417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 668: u = 3 + 668*64 = 42755, B = 24626962, arrivals 150/74. -/
theorem cell5_arrivals :
    iter 150 24626962 = 1 ∧ iter 74 221642657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24626962 ↔ P 221642657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 24626962 = iter 149 221642657 := by
  decide +kernel
/-- Cell 6 at j = 668: u = 99 + 668*128 = 85603, B = 49307410, arrivals 94/94. -/
theorem cell6_arrivals :
    iter 94 49307410 = 1 ∧ iter 94 443766689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49307410 ↔ P 443766689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 78, value 74. -/
theorem cell6_meet : iter 78 49307410 = iter 78 443766689 := by
  decide +kernel
/-- Cell 7 at j = 668: u = 35 + 668*256 = 171043, B = 98520850, arrivals 76/76. -/
theorem cell7_arrivals :
    iter 76 98520850 = 1 ∧ iter 76 886687649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98520850 ↔ P 886687649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9863210. -/
theorem cell7_meet : iter 16 98520850 = iter 16 886687649 := by
  decide +kernel
/-- Cell 8 at j = 668: u = 419 + 668*512 = 342435, B = 197242642, arrivals 96/77. -/
theorem cell8_arrivals :
    iter 96 197242642 = 1 ∧ iter 77 1775183777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197242642 ↔ P 1775183777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 197242642 ≠ iter k 1775183777 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 668: u = 675 + 668*1024 = 684707, B = 394391314, arrivals 135/154. -/
theorem cell9_arrivals :
    iter 135 394391314 = 1 ∧ iter 154 3549521825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394391314 ↔ P 3549521825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 394391314 ≠ iter k 3549521825 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 668: u = 163 + 668*2048 = 1368227, B = 788098834, arrivals 82/120. -/
theorem cell10_arrivals :
    iter 82 788098834 = 1 ∧ iter 120 7092889505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788098834 ↔ P 7092889505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 119, value 2. -/
theorem cell10_meet : iter 119 788098834 = iter 119 7092889505 := by
  decide +kernel
/-- Cell 11 at j = 668: u = 1187 + 668*4096 = 2737315, B = 1576693522, arrivals 156/132. -/
theorem cell11_arrivals :
    iter 156 1576693522 = 1 ∧ iter 132 14190241697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1576693522 ↔ P 14190241697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 1576693522 = iter 155 14190241697 := by
  decide +kernel
/-- Cell 12 at j = 668: u = 7331 + 668*8192 = 5479587, B = 3156242194, arrivals 119/203. -/
theorem cell12_arrivals :
    iter 119 3156242194 = 1 ∧ iter 203 28406179745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3156242194 ↔ P 28406179745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 202, value 2. -/
theorem cell12_meet : iter 202 3156242194 = iter 202 28406179745 := by
  decide +kernel
/-- Cell 13 at j = 668: u = 3235 + 668*16384 = 10947747, B = 6305902354, arrivals 223/150. -/
theorem cell13_arrivals :
    iter 223 6305902354 = 1 ∧ iter 150 56753121185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6305902354 ↔ P 56753121185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6305902354 ≠ iter k 56753121185 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 668: u = 11427 + 668*32768 = 21900451, B = 12614659858, arrivals 262/186. -/
theorem cell14_arrivals :
    iter 262 12614659858 = 1 ∧ iter 186 113531938721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12614659858 ↔ P 113531938721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 261, value 2. -/
theorem cell14_meet : iter 261 12614659858 = iter 261 113531938721 := by
  decide +kernel
/-- Cell 16 at j = 668: u = 27811 + 668*131072 = 87583907, B = 50448330514, arrivals 137/123. -/
theorem cell16_arrivals :
    iter 137 50448330514 = 1 ∧ iter 123 454034974625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50448330514 ↔ P 454034974625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 136, value 2. -/
theorem cell16_meet : iter 136 50448330514 = iter 136 454034974625 := by
  decide +kernel
/-- Cell 17 at j = 668: u = 224419 + 668*262144 = 175336611, B = 100993888018, arrivals 105/143. -/
theorem cell17_arrivals :
    iter 105 100993888018 = 1 ∧ iter 143 908944992161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100993888018 ↔ P 908944992161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 2. -/
theorem cell17_meet : iter 142 100993888018 = iter 142 908944992161 := by
  decide +kernel
/-- Cell 18 at j = 668: u = 93347 + 668*524288 = 350317731, B = 201783013138, arrivals 228/155. -/
theorem cell18_arrivals :
    iter 228 201783013138 = 1 ∧ iter 155 1816047118241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201783013138 ↔ P 1816047118241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 201783013138 ≠ iter k 1816047118241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 668: u = 409824419 + 668*452984832 = 303003692195, B = 174530126704402, arrivals 317/244. -/
theorem cell28_arrivals :
    iter 317 174530126704402 = 1 ∧ iter 244 1570771140339617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174530126704402 ↔ P 1570771140339617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 174530126704402 ≠ iter k 1570771140339617 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 668: [0, 1, 2, 3, 4, 8, 9, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 769618 ≠ iter k 6926561 ∧
    iter k 1539730 ≠ iter k 13857569 ∧
    iter k 3082258 ≠ iter k 27740321 ∧
    iter k 6162706 ≠ iter k 55464353 ∧
    iter k 12323602 ≠ iter k 110912417 ∧
    iter k 197242642 ≠ iter k 1775183777 ∧
    iter k 394391314 ≠ iter k 3549521825 ∧
    iter k 6305902354 ≠ iter k 56753121185 ∧
    iter k 201783013138 ≠ iter k 1816047118241 ∧
    iter k 174530126704402 ≠ iter k 1570771140339617 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ668

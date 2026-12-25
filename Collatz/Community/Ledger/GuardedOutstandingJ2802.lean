set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2802.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2802, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2802 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2802.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2802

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










/-- Cell 0 at j = 2802: u = 0 + 2802*2 = 5604, B = 3227986, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 3227986 = 1 ∧ iter 117 29051873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3227986 ↔ P 29051873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 90, value 209. -/
theorem cell0_meet : iter 90 3227986 = iter 90 29051873 := by
  decide +kernel
/-- Cell 1 at j = 2802: u = 1 + 2802*4 = 11209, B = 6456466, arrivals 56/118. -/
theorem cell1_arrivals :
    iter 56 6456466 = 1 ∧ iter 118 58108193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6456466 ↔ P 58108193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6456466 = iter 117 58108193 := by
  decide +kernel
/-- Cell 2 at j = 2802: u = 7 + 2802*8 = 22423, B = 12915730, arrivals 111/157. -/
theorem cell2_arrivals :
    iter 111 12915730 = 1 ∧ iter 157 116241569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12915730 ↔ P 116241569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 12915730 = iter 156 116241569 := by
  decide +kernel
/-- Cell 3 at j = 2802: u = 11 + 2802*16 = 44843, B = 25829650, arrivals 139/131. -/
theorem cell3_arrivals :
    iter 139 25829650 = 1 ∧ iter 131 232466849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25829650 ↔ P 232466849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 25829650 = iter 138 232466849 := by
  decide +kernel
/-- Cell 4 at j = 2802: u = 19 + 2802*32 = 89683, B = 51657490, arrivals 83/224. -/
theorem cell4_arrivals :
    iter 83 51657490 = 1 ∧ iter 224 464917409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51657490 ↔ P 464917409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51657490 ≠ iter k 464917409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2802: u = 3 + 2802*64 = 179331, B = 103294738, arrivals 133/160. -/
theorem cell5_arrivals :
    iter 133 103294738 = 1 ∧ iter 160 929652641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103294738 ↔ P 929652641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103294738 ≠ iter k 929652641 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2802: u = 99 + 2802*128 = 358755, B = 206642962, arrivals 123/96. -/
theorem cell6_arrivals :
    iter 123 206642962 = 1 ∧ iter 96 1859786657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206642962 ↔ P 1859786657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 206642962 ≠ iter k 1859786657 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2802: u = 35 + 2802*256 = 717347, B = 413191954, arrivals 154/62. -/
theorem cell7_arrivals :
    iter 154 413191954 = 1 ∧ iter 62 3718727585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413191954 ↔ P 3718727585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 413191954 = iter 153 3718727585 := by
  decide +kernel
/-- Cell 8 at j = 2802: u = 419 + 2802*512 = 1435043, B = 826584850, arrivals 201/201. -/
theorem cell8_arrivals :
    iter 201 826584850 = 1 ∧ iter 201 7439263649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826584850 ↔ P 7439263649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 139643696. -/
theorem cell8_meet : iter 20 826584850 = iter 20 7439263649 := by
  decide +kernel
/-- Cell 9 at j = 2802: u = 675 + 2802*1024 = 2869923, B = 1653075730, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 1653075730 = 1 ∧ iter 126 14877681569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1653075730 ↔ P 14877681569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 58908836. -/
theorem cell9_meet : iter 27 1653075730 = iter 27 14877681569 := by
  decide +kernel
/-- Cell 10 at j = 2802: u = 163 + 2802*2048 = 5738659, B = 3305467666, arrivals 138/249. -/
theorem cell10_arrivals :
    iter 138 3305467666 = 1 ∧ iter 249 29749208993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3305467666 ↔ P 29749208993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3305467666 ≠ iter k 29749208993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2802: u = 1187 + 2802*4096 = 11478179, B = 6611431186, arrivals 231/231. -/
theorem cell11_arrivals :
    iter 231 6611431186 = 1 ∧ iter 231 59502880673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6611431186 ↔ P 59502880673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 290. -/
theorem cell11_meet : iter 156 6611431186 = iter 156 59502880673 := by
  decide +kernel
/-- Cell 12 at j = 2802: u = 7331 + 2802*8192 = 22961315, B = 13225717522, arrivals 167/297. -/
theorem cell12_arrivals :
    iter 167 13225717522 = 1 ∧ iter 297 119031457697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13225717522 ↔ P 119031457697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 296, value 2. -/
theorem cell12_meet : iter 296 13225717522 = iter 296 119031457697 := by
  decide +kernel
/-- Cell 13 at j = 2802: u = 3235 + 2802*16384 = 45911203, B = 26444853010, arrivals 141/160. -/
theorem cell13_arrivals :
    iter 141 26444853010 = 1 ∧ iter 160 238003677089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26444853010 ↔ P 238003677089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26444853010 ≠ iter k 238003677089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2802: u = 11427 + 2802*32768 = 91827363, B = 52892561170, arrivals 131/131. -/
theorem cell14_arrivals :
    iter 131 52892561170 = 1 ∧ iter 131 476033050529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52892561170 ↔ P 476033050529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 104, value 209. -/
theorem cell14_meet : iter 104 52892561170 = iter 104 476033050529 := by
  decide +kernel
/-- Cell 16 at j = 2802: u = 27811 + 2802*131072 = 367291555, B = 211559935762, arrivals 98/133. -/
theorem cell16_arrivals :
    iter 98 211559935762 = 1 ∧ iter 133 1904039421857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211559935762 ↔ P 1904039421857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 211559935762 ≠ iter k 1904039421857 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2802: u = 224419 + 2802*262144 = 734751907, B = 423217098514, arrivals 164/237. -/
theorem cell17_arrivals :
    iter 164 423217098514 = 1 ∧ iter 237 3808953886625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423217098514 ↔ P 3808953886625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 423217098514 ≠ iter k 3808953886625 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2802: u = 93347 + 2802*524288 = 1469148323, B = 846229434130, arrivals 154/135. -/
theorem cell18_arrivals :
    iter 154 846229434130 = 1 ∧ iter 135 7616064907169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846229434130 ↔ P 7616064907169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 846229434130 ≠ iter k 7616064907169 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2802: u = 409824419 + 2802*452984832 = 1269673323683, B = 731331834441490, arrivals 170/186. -/
theorem cell28_arrivals :
    iter 170 731331834441490 = 1 ∧ iter 186 6581986509973409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731331834441490 ↔ P 6581986509973409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 185, value 2. -/
theorem cell28_meet : iter 185 731331834441490 = iter 185 6581986509973409 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2802: [4, 5, 6, 10, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 51657490 ≠ iter k 464917409 ∧
    iter k 103294738 ≠ iter k 929652641 ∧
    iter k 206642962 ≠ iter k 1859786657 ∧
    iter k 3305467666 ≠ iter k 29749208993 ∧
    iter k 26444853010 ≠ iter k 238003677089 ∧
    iter k 211559935762 ≠ iter k 1904039421857 ∧
    iter k 423217098514 ≠ iter k 3808953886625 ∧
    iter k 846229434130 ≠ iter k 7616064907169 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2802

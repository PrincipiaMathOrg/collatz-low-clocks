set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 850.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 850, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 850 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 850.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ850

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










/-- Cell 0 at j = 850: u = 0 + 850*2 = 1700, B = 979282, arrivals 101/101. -/
theorem cell0_arrivals :
    iter 101 979282 = 1 ∧ iter 101 8813537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979282 ↔ P 8813537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 86, value 38. -/
theorem cell0_meet : iter 86 979282 = iter 86 8813537 := by
  decide +kernel
/-- Cell 1 at j = 850: u = 1 + 850*4 = 3401, B = 1959058, arrivals 102/102. -/
theorem cell1_arrivals :
    iter 102 1959058 = 1 ∧ iter 102 17631521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1959058 ↔ P 17631521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 80, value 533. -/
theorem cell1_meet : iter 80 1959058 = iter 80 17631521 := by
  decide +kernel
/-- Cell 2 at j = 850: u = 7 + 850*8 = 6807, B = 3920914, arrivals 122/336. -/
theorem cell2_arrivals :
    iter 122 3920914 = 1 ∧ iter 336 35288225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3920914 ↔ P 35288225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 335, value 2. -/
theorem cell2_meet : iter 335 3920914 = iter 335 35288225 := by
  decide +kernel
/-- Cell 3 at j = 850: u = 11 + 850*16 = 13611, B = 7840018, arrivals 85/142. -/
theorem cell3_arrivals :
    iter 85 7840018 = 1 ∧ iter 142 70560161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7840018 ↔ P 70560161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7840018 ≠ iter k 70560161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 850: u = 19 + 850*32 = 27219, B = 15678226, arrivals 86/86. -/
theorem cell4_arrivals :
    iter 86 15678226 = 1 ∧ iter 86 141104033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15678226 ↔ P 141104033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 41, value 24860. -/
theorem cell4_meet : iter 41 15678226 = iter 41 141104033 := by
  decide +kernel
/-- Cell 5 at j = 850: u = 3 + 850*64 = 54403, B = 31336210, arrivals 144/106. -/
theorem cell5_arrivals :
    iter 144 31336210 = 1 ∧ iter 106 282025889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31336210 ↔ P 282025889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 31336210 = iter 143 282025889 := by
  decide +kernel
/-- Cell 6 at j = 850: u = 99 + 850*128 = 108899, B = 62725906, arrivals 164/118. -/
theorem cell6_arrivals :
    iter 164 62725906 = 1 ∧ iter 118 564533153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62725906 ↔ P 564533153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 62725906 = iter 163 564533153 := by
  decide +kernel
/-- Cell 7 at j = 850: u = 35 + 850*256 = 217635, B = 125357842, arrivals 108/184. -/
theorem cell7_arrivals :
    iter 108 125357842 = 1 ∧ iter 184 1128220577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125357842 ↔ P 1128220577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 183, value 2. -/
theorem cell7_meet : iter 183 125357842 = iter 183 1128220577 := by
  decide +kernel
/-- Cell 8 at j = 850: u = 419 + 850*512 = 435619, B = 250916626, arrivals 109/109. -/
theorem cell8_arrivals :
    iter 109 250916626 = 1 ∧ iter 109 2258249633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250916626 ↔ P 2258249633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 42389993. -/
theorem cell8_meet : iter 20 250916626 = iter 20 2258249633 := by
  decide +kernel
/-- Cell 9 at j = 850: u = 675 + 850*1024 = 871075, B = 501739282, arrivals 278/175. -/
theorem cell9_arrivals :
    iter 278 501739282 = 1 ∧ iter 175 4515653537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501739282 ↔ P 4515653537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 501739282 ≠ iter k 4515653537 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 850: u = 163 + 850*2048 = 1740963, B = 1002794770, arrivals 111/157. -/
theorem cell10_arrivals :
    iter 111 1002794770 = 1 ∧ iter 157 9025152929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002794770 ↔ P 9025152929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 1002794770 = iter 156 9025152929 := by
  decide +kernel
/-- Cell 11 at j = 850: u = 1187 + 850*4096 = 3482787, B = 2006085394, arrivals 142/112. -/
theorem cell11_arrivals :
    iter 142 2006085394 = 1 ∧ iter 112 18054768545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2006085394 ↔ P 18054768545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 2006085394 = iter 141 18054768545 := by
  decide +kernel
/-- Cell 12 at j = 850: u = 7331 + 850*8192 = 6970531, B = 4015025938, arrivals 151/300. -/
theorem cell12_arrivals :
    iter 151 4015025938 = 1 ∧ iter 300 36135233441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4015025938 ↔ P 36135233441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4015025938 ≠ iter k 36135233441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 850: u = 3235 + 850*16384 = 13929635, B = 8023469842, arrivals 114/217. -/
theorem cell13_arrivals :
    iter 114 8023469842 = 1 ∧ iter 217 72211228577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8023469842 ↔ P 72211228577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8023469842 ≠ iter k 72211228577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 850: u = 11427 + 850*32768 = 27864227, B = 16049794834, arrivals 199/164. -/
theorem cell14_arrivals :
    iter 199 16049794834 = 1 ∧ iter 164 144448153505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16049794834 ↔ P 144448153505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16049794834 ≠ iter k 144448153505 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 850: u = 27811 + 850*131072 = 111439011, B = 64188870418, arrivals 193/117. -/
theorem cell16_arrivals :
    iter 193 64188870418 = 1 ∧ iter 117 577699833761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64188870418 ↔ P 577699833761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 192, value 2. -/
theorem cell16_meet : iter 192 64188870418 = iter 192 577699833761 := by
  decide +kernel
/-- Cell 17 at j = 850: u = 224419 + 850*262144 = 223046819, B = 128474967826, arrivals 118/183. -/
theorem cell17_arrivals :
    iter 118 128474967826 = 1 ∧ iter 183 1156274710433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128474967826 ↔ P 1156274710433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 128474967826 ≠ iter k 1156274710433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 850: u = 93347 + 850*524288 = 445738147, B = 256745172754, arrivals 203/119. -/
theorem cell18_arrivals :
    iter 203 256745172754 = 1 ∧ iter 119 2310706554785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256745172754 ↔ P 2310706554785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 256745172754 = iter 202 2310706554785 := by
  decide +kernel
/-- Cell 28 at j = 850: u = 409824419 + 850*452984832 = 385446931619, B = 222017432612626, arrivals 173/162. -/
theorem cell28_arrivals :
    iter 173 222017432612626 = 1 ∧ iter 162 1998156893513633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222017432612626 ↔ P 1998156893513633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 222017432612626 ≠ iter k 1998156893513633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 850: [3, 9, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7840018 ≠ iter k 70560161 ∧
    iter k 501739282 ≠ iter k 4515653537 ∧
    iter k 4015025938 ≠ iter k 36135233441 ∧
    iter k 8023469842 ≠ iter k 72211228577 ∧
    iter k 16049794834 ≠ iter k 144448153505 ∧
    iter k 128474967826 ≠ iter k 1156274710433 ∧
    iter k 222017432612626 ≠ iter k 1998156893513633 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ850

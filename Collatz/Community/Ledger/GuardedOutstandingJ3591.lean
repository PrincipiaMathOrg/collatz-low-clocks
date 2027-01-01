set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3591.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3591, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3591 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3591.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3591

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










/-- Cell 0 at j = 3591: u = 0 + 3591*2 = 7182, B = 4136914, arrivals 130/138. -/
theorem cell0_arrivals :
    iter 130 4136914 = 1 ∧ iter 138 37232225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4136914 ↔ P 37232225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4136914 = iter 137 37232225 := by
  decide +kernel
/-- Cell 1 at j = 3591: u = 1 + 3591*4 = 14365, B = 8274322, arrivals 58/150. -/
theorem cell1_arrivals :
    iter 58 8274322 = 1 ∧ iter 150 74468897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8274322 ↔ P 74468897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 8274322 = iter 149 74468897 := by
  decide +kernel
/-- Cell 2 at j = 3591: u = 7 + 3591*8 = 28735, B = 16551442, arrivals 94/132. -/
theorem cell2_arrivals :
    iter 94 16551442 = 1 ∧ iter 132 148962977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16551442 ↔ P 148962977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 16551442 = iter 131 148962977 := by
  decide +kernel
/-- Cell 3 at j = 3591: u = 11 + 3591*16 = 57467, B = 33101074, arrivals 198/171. -/
theorem cell3_arrivals :
    iter 198 33101074 = 1 ∧ iter 171 297909665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33101074 ↔ P 297909665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33101074 ≠ iter k 297909665 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3591: u = 19 + 3591*32 = 114931, B = 66200338, arrivals 134/199. -/
theorem cell4_arrivals :
    iter 134 66200338 = 1 ∧ iter 199 595803041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66200338 ↔ P 595803041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66200338 ≠ iter k 595803041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3591: u = 3 + 3591*64 = 229827, B = 132380434, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 132380434 = 1 ∧ iter 143 1191423905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132380434 ↔ P 1191423905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 106, value 7688. -/
theorem cell5_meet : iter 106 132380434 = iter 106 1191423905 := by
  decide +kernel
/-- Cell 6 at j = 3591: u = 99 + 3591*128 = 459747, B = 264814354, arrivals 117/201. -/
theorem cell6_arrivals :
    iter 117 264814354 = 1 ∧ iter 201 2383329185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264814354 ↔ P 2383329185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 200, value 2. -/
theorem cell6_meet : iter 200 264814354 = iter 200 2383329185 := by
  decide +kernel
/-- Cell 7 at j = 3591: u = 35 + 3591*256 = 919331, B = 529534738, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 529534738 = 1 ∧ iter 83 4765812641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529534738 ↔ P 4765812641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 43, value 209909. -/
theorem cell7_meet : iter 43 529534738 = iter 43 4765812641 := by
  decide +kernel
/-- Cell 8 at j = 3591: u = 419 + 3591*512 = 1839011, B = 1059270418, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1059270418 = 1 ∧ iter 119 9533433761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059270418 ↔ P 9533433761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 104, value 38. -/
theorem cell8_meet : iter 104 1059270418 = iter 104 9533433761 := by
  decide +kernel
/-- Cell 9 at j = 3591: u = 675 + 3591*1024 = 3677859, B = 2118446866, arrivals 120/139. -/
theorem cell9_arrivals :
    iter 120 2118446866 = 1 ∧ iter 139 19066021793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2118446866 ↔ P 19066021793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2118446866 ≠ iter k 19066021793 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3591: u = 163 + 3591*2048 = 7354531, B = 4236209938, arrivals 148/121. -/
theorem cell10_arrivals :
    iter 148 4236209938 = 1 ∧ iter 121 38125889441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4236209938 ↔ P 38125889441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4236209938 ≠ iter k 38125889441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3591: u = 1187 + 3591*4096 = 14709923, B = 8472915730, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 8472915730 = 1 ∧ iter 179 76256241569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8472915730 ↔ P 76256241569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 7557023. -/
theorem cell11_meet : iter 45 8472915730 = iter 45 76256241569 := by
  decide +kernel
/-- Cell 12 at j = 3591: u = 7331 + 3591*8192 = 29424803, B = 16948686610, arrivals 180/188. -/
theorem cell12_arrivals :
    iter 180 16948686610 = 1 ∧ iter 188 152538179489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16948686610 ↔ P 152538179489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 16948686610 = iter 187 152538179489 := by
  decide +kernel
/-- Cell 13 at j = 3591: u = 3235 + 3591*16384 = 58838179, B = 33890791186, arrivals 151/124. -/
theorem cell13_arrivals :
    iter 151 33890791186 = 1 ∧ iter 124 305017120673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33890791186 ↔ P 305017120673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33890791186 ≠ iter k 305017120673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3591: u = 11427 + 3591*32768 = 117681315, B = 67784437522, arrivals 90/136. -/
theorem cell14_arrivals :
    iter 90 67784437522 = 1 ∧ iter 136 610059937697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67784437522 ↔ P 610059937697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 135, value 2. -/
theorem cell14_meet : iter 135 67784437522 = iter 135 610059937697 := by
  decide +kernel
/-- Cell 16 at j = 3591: u = 27811 + 3591*131072 = 470707363, B = 271127441170, arrivals 222/154. -/
theorem cell16_arrivals :
    iter 222 271127441170 = 1 ∧ iter 154 2440146970529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271127441170 ↔ P 2440146970529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 221, value 2. -/
theorem cell16_meet : iter 221 271127441170 = iter 221 2440146970529 := by
  decide +kernel
/-- Cell 17 at j = 3591: u = 224419 + 3591*262144 = 941583523, B = 542352109330, arrivals 212/185. -/
theorem cell17_arrivals :
    iter 212 542352109330 = 1 ∧ iter 185 4881168983969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542352109330 ↔ P 4881168983969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 542352109330 ≠ iter k 4881168983969 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3591: u = 93347 + 3591*524288 = 1882811555, B = 1084499455762, arrivals 156/156. -/
theorem cell18_arrivals :
    iter 156 1084499455762 = 1 ∧ iter 156 9760495101857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084499455762 ↔ P 9760495101857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 119, value 7688. -/
theorem cell18_meet : iter 119 1084499455762 = iter 119 9760495101857 := by
  decide +kernel
/-- Cell 28 at j = 3591: u = 409824419 + 3591*452984832 = 1627078356131, B = 937197133131538, arrivals 191/161. -/
theorem cell28_arrivals :
    iter 191 937197133131538 = 1 ∧ iter 161 8434774198183841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937197133131538 ↔ P 8434774198183841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 937197133131538 = iter 190 8434774198183841 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3591: [3, 4, 9, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 33101074 ≠ iter k 297909665 ∧
    iter k 66200338 ≠ iter k 595803041 ∧
    iter k 2118446866 ≠ iter k 19066021793 ∧
    iter k 4236209938 ≠ iter k 38125889441 ∧
    iter k 33890791186 ≠ iter k 305017120673 ∧
    iter k 542352109330 ≠ iter k 4881168983969 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3591

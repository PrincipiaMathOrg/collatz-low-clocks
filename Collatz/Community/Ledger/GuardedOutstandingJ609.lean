set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 609.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 609, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 609 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 609.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ609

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










/-- Cell 0 at j = 609: u = 0 + 609*2 = 1218, B = 701650, arrivals 102/121. -/
theorem cell0_arrivals :
    iter 102 701650 = 1 ∧ iter 121 6314849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701650 ↔ P 6314849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 701650 ≠ iter k 6314849 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 609: u = 1 + 609*4 = 2437, B = 1403794, arrivals 176/149. -/
theorem cell1_arrivals :
    iter 176 1403794 = 1 ∧ iter 149 12634145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1403794 ↔ P 12634145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1403794 ≠ iter k 12634145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 609: u = 7 + 609*8 = 4879, B = 2810386, arrivals 74/131. -/
theorem cell2_arrivals :
    iter 74 2810386 = 1 ∧ iter 131 25293473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2810386 ↔ P 25293473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2810386 ≠ iter k 25293473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 609: u = 11 + 609*16 = 9755, B = 5618962, arrivals 178/89. -/
theorem cell3_arrivals :
    iter 178 5618962 = 1 ∧ iter 89 50570657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5618962 ↔ P 50570657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5618962 ≠ iter k 50570657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 609: u = 19 + 609*32 = 19507, B = 11236114, arrivals 179/106. -/
theorem cell4_arrivals :
    iter 179 11236114 = 1 ∧ iter 106 101125025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11236114 ↔ P 101125025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11236114 ≠ iter k 101125025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 609: u = 3 + 609*64 = 38979, B = 22451986, arrivals 123/161. -/
theorem cell5_arrivals :
    iter 123 22451986 = 1 ∧ iter 161 202067873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22451986 ↔ P 202067873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 22451986 = iter 160 202067873 := by
  decide +kernel
/-- Cell 6 at j = 609: u = 99 + 609*128 = 78051, B = 44957458, arrivals 78/78. -/
theorem cell6_arrivals :
    iter 78 44957458 = 1 ∧ iter 78 404617121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44957458 ↔ P 404617121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 600788. -/
theorem cell6_meet : iter 30 44957458 = iter 30 404617121 := by
  decide +kernel
/-- Cell 7 at j = 609: u = 35 + 609*256 = 155939, B = 89820946, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 89820946 = 1 ∧ iter 109 808388513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89820946 ↔ P 808388513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 13488356. -/
theorem cell7_meet : iter 17 89820946 = iter 17 808388513 := by
  decide +kernel
/-- Cell 8 at j = 609: u = 419 + 609*512 = 312227, B = 179842834, arrivals 156/94. -/
theorem cell8_arrivals :
    iter 156 179842834 = 1 ∧ iter 94 1618585505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179842834 ↔ P 1618585505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 155, value 2. -/
theorem cell8_meet : iter 155 179842834 = iter 155 1618585505 := by
  decide +kernel
/-- Cell 9 at j = 609: u = 675 + 609*1024 = 624291, B = 359591698, arrivals 95/95. -/
theorem cell9_arrivals :
    iter 95 359591698 = 1 ∧ iter 95 3236325281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359591698 ↔ P 3236325281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 22781108. -/
theorem cell9_meet : iter 23 359591698 = iter 23 3236325281 := by
  decide +kernel
/-- Cell 10 at j = 609: u = 163 + 609*2048 = 1247395, B = 718499602, arrivals 82/147. -/
theorem cell10_arrivals :
    iter 82 718499602 = 1 ∧ iter 147 6466496417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718499602 ↔ P 6466496417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 718499602 ≠ iter k 6466496417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 609: u = 1187 + 609*4096 = 2495651, B = 1437495058, arrivals 102/148. -/
theorem cell11_arrivals :
    iter 102 1437495058 = 1 ∧ iter 148 12937455521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1437495058 ↔ P 12937455521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 147, value 2. -/
theorem cell11_meet : iter 147 1437495058 = iter 147 12937455521 := by
  decide +kernel
/-- Cell 12 at j = 609: u = 7331 + 609*8192 = 4996259, B = 2877845266, arrivals 152/187. -/
theorem cell12_arrivals :
    iter 152 2877845266 = 1 ∧ iter 187 25900607393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2877845266 ↔ P 25900607393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2877845266 ≠ iter k 25900607393 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 609: u = 3235 + 609*16384 = 9981091, B = 5749108498, arrivals 99/226. -/
theorem cell13_arrivals :
    iter 99 5749108498 = 1 ∧ iter 226 51741976481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5749108498 ↔ P 51741976481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5749108498 ≠ iter k 51741976481 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 609: u = 11427 + 609*32768 = 19967139, B = 11501072146, arrivals 132/208. -/
theorem cell14_arrivals :
    iter 132 11501072146 = 1 ∧ iter 208 103509649313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11501072146 ↔ P 103509649313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 11501072146 = iter 207 103509649313 := by
  decide +kernel
/-- Cell 16 at j = 609: u = 27811 + 609*131072 = 79850659, B = 45993979666, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 45993979666 = 1 ∧ iter 118 413945816993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45993979666 ↔ P 413945816993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 5402099. -/
theorem cell16_meet : iter 40 45993979666 = iter 40 413945816993 := by
  decide +kernel
/-- Cell 17 at j = 609: u = 224419 + 609*262144 = 159870115, B = 92085186322, arrivals 119/119. -/
theorem cell17_arrivals :
    iter 119 92085186322 = 1 ∧ iter 119 828766676897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92085186322 ↔ P 828766676897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 40, value 10815617. -/
theorem cell17_meet : iter 40 92085186322 = iter 40 828766676897 := by
  decide +kernel
/-- Cell 18 at j = 609: u = 93347 + 609*524288 = 319384739, B = 183965609746, arrivals 188/120. -/
theorem cell18_arrivals :
    iter 188 183965609746 = 1 ∧ iter 120 1655690487713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183965609746 ↔ P 1655690487713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 187, value 2. -/
theorem cell18_meet : iter 187 183965609746 = iter 187 1655690487713 := by
  decide +kernel
/-- Cell 28 at j = 609: u = 409824419 + 609*452984832 = 276277587107, B = 159135890173714, arrivals 144/209. -/
theorem cell28_arrivals :
    iter 144 159135890173714 = 1 ∧ iter 209 1432223011563425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159135890173714 ↔ P 1432223011563425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 159135890173714 ≠ iter k 1432223011563425 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 609: [0, 1, 2, 3, 4, 10, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 701650 ≠ iter k 6314849 ∧
    iter k 1403794 ≠ iter k 12634145 ∧
    iter k 2810386 ≠ iter k 25293473 ∧
    iter k 5618962 ≠ iter k 50570657 ∧
    iter k 11236114 ≠ iter k 101125025 ∧
    iter k 718499602 ≠ iter k 6466496417 ∧
    iter k 2877845266 ≠ iter k 25900607393 ∧
    iter k 5749108498 ≠ iter k 51741976481 ∧
    iter k 159135890173714 ≠ iter k 1432223011563425 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ609

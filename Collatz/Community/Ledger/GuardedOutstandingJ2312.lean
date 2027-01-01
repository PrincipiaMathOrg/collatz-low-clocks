set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2312.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2312, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2312 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2312.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2312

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










/-- Cell 0 at j = 2312: u = 0 + 2312*2 = 4624, B = 2663506, arrivals 142/142. -/
theorem cell0_arrivals :
    iter 142 2663506 = 1 ∧ iter 142 23971553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2663506 ↔ P 23971553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 54, value 3383. -/
theorem cell0_meet : iter 54 2663506 = iter 54 23971553 := by
  decide +kernel
/-- Cell 1 at j = 2312: u = 1 + 2312*4 = 9249, B = 5327506, arrivals 97/143. -/
theorem cell1_arrivals :
    iter 97 5327506 = 1 ∧ iter 143 47947553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5327506 ↔ P 47947553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5327506 = iter 142 47947553 := by
  decide +kernel
/-- Cell 2 at j = 2312: u = 7 + 2312*8 = 18503, B = 10657810, arrivals 117/125. -/
theorem cell2_arrivals :
    iter 117 10657810 = 1 ∧ iter 125 95920289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10657810 ↔ P 95920289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 10657810 = iter 124 95920289 := by
  decide +kernel
/-- Cell 3 at j = 2312: u = 11 + 2312*16 = 37003, B = 21313810, arrivals 99/153. -/
theorem cell3_arrivals :
    iter 99 21313810 = 1 ∧ iter 153 191824289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21313810 ↔ P 191824289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 21313810 = iter 152 191824289 := by
  decide +kernel
/-- Cell 4 at j = 2312: u = 19 + 2312*32 = 74003, B = 42625810, arrivals 127/127. -/
theorem cell4_arrivals :
    iter 127 42625810 = 1 ∧ iter 127 383632289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42625810 ↔ P 383632289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 2700461. -/
theorem cell4_meet : iter 23 42625810 = iter 23 383632289 := by
  decide +kernel
/-- Cell 5 at j = 2312: u = 3 + 2312*64 = 147971, B = 85231378, arrivals 128/117. -/
theorem cell5_arrivals :
    iter 128 85231378 = 1 ∧ iter 117 767082401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85231378 ↔ P 767082401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85231378 ≠ iter k 767082401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2312: u = 99 + 2312*128 = 296035, B = 170516242, arrivals 156/156. -/
theorem cell6_arrivals :
    iter 156 170516242 = 1 ∧ iter 156 1534646177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170516242 ↔ P 1534646177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 10802666. -/
theorem cell6_meet : iter 23 170516242 = iter 23 1534646177 := by
  decide +kernel
/-- Cell 7 at j = 2312: u = 35 + 2312*256 = 591907, B = 340938514, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 340938514 = 1 ∧ iter 157 3068446625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340938514 ↔ P 3068446625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34132349. -/
theorem cell7_meet : iter 16 340938514 = iter 16 3068446625 := by
  decide +kernel
/-- Cell 8 at j = 2312: u = 419 + 2312*512 = 1184163, B = 682077970, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 682077970 = 1 ∧ iter 158 6138701729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682077970 ↔ P 6138701729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 51213611. -/
theorem cell8_meet : iter 18 682077970 = iter 18 6138701729 := by
  decide +kernel
/-- Cell 9 at j = 2312: u = 675 + 2312*1024 = 2368163, B = 1364061970, arrivals 89/89. -/
theorem cell9_arrivals :
    iter 89 1364061970 = 1 ∧ iter 89 12276557729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1364061970 ↔ P 12276557729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 28805672. -/
theorem cell9_meet : iter 23 1364061970 = iter 23 12276557729 := by
  decide +kernel
/-- Cell 10 at j = 2312: u = 163 + 2312*2048 = 4735139, B = 2727440146, arrivals 122/174. -/
theorem cell10_arrivals :
    iter 122 2727440146 = 1 ∧ iter 174 24546961313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2727440146 ↔ P 24546961313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 2727440146 = iter 173 24546961313 := by
  decide +kernel
/-- Cell 11 at j = 2312: u = 1187 + 2312*4096 = 9471139, B = 5455376146, arrivals 153/153. -/
theorem cell11_arrivals :
    iter 153 5455376146 = 1 ∧ iter 153 49098385313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5455376146 ↔ P 49098385313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 12150452. -/
theorem cell11_meet : iter 31 5455376146 = iter 31 49098385313 := by
  decide +kernel
/-- Cell 12 at j = 2312: u = 7331 + 2312*8192 = 18947235, B = 10913607442, arrivals 92/303. -/
theorem cell12_arrivals :
    iter 92 10913607442 = 1 ∧ iter 303 98222466977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10913607442 ↔ P 98222466977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10913607442 ≠ iter k 98222466977 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2312: u = 3235 + 2312*16384 = 37883043, B = 21820632850, arrivals 201/117. -/
theorem cell13_arrivals :
    iter 201 21820632850 = 1 ∧ iter 117 196385695649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21820632850 ↔ P 196385695649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21820632850 = iter 200 196385695649 := by
  decide +kernel
/-- Cell 14 at j = 2312: u = 11427 + 2312*32768 = 75771043, B = 43644120850, arrivals 110/110. -/
theorem cell14_arrivals :
    iter 110 43644120850 = 1 ∧ iter 110 392797087649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43644120850 ↔ P 392797087649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 194412170. -/
theorem cell14_meet : iter 30 43644120850 = iter 30 392797087649 := by
  decide +kernel
/-- Cell 16 at j = 2312: u = 27811 + 2312*131072 = 303066275, B = 174566174482, arrivals 204/158. -/
theorem cell16_arrivals :
    iter 204 174566174482 = 1 ∧ iter 158 1571095570337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174566174482 ↔ P 1571095570337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 174566174482 = iter 203 1571095570337 := by
  decide +kernel
/-- Cell 17 at j = 2312: u = 224419 + 2312*262144 = 606301347, B = 349229575954, arrivals 132/205. -/
theorem cell17_arrivals :
    iter 132 349229575954 = 1 ∧ iter 205 3143066183585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349229575954 ↔ P 3143066183585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 349229575954 ≠ iter k 3143066183585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2312: u = 93347 + 2312*524288 = 1212247203, B = 698254389010, arrivals 130/206. -/
theorem cell18_arrivals :
    iter 130 698254389010 = 1 ∧ iter 206 6284289501089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698254389010 ↔ P 6284289501089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 205, value 2. -/
theorem cell18_meet : iter 205 698254389010 = iter 205 6284289501089 := by
  decide +kernel
/-- Cell 28 at j = 2312: u = 409824419 + 2312*452984832 = 1047710756003, B = 603481395457810, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 603481395457810 = 1 ∧ iter 230 5431332559120289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603481395457810 ↔ P 5431332559120289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 125, value 66827. -/
theorem cell28_meet : iter 125 603481395457810 = iter 125 5431332559120289 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2312: [5, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 85231378 ≠ iter k 767082401 ∧
    iter k 10913607442 ≠ iter k 98222466977 ∧
    iter k 349229575954 ≠ iter k 3143066183585 :=
  ⟨cell5_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2312

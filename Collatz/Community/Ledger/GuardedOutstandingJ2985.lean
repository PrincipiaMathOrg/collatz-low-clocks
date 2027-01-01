set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2985.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2985, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2985 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2985.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2985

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










/-- Cell 0 at j = 2985: u = 0 + 2985*2 = 5970, B = 3438802, arrivals 144/87. -/
theorem cell0_arrivals :
    iter 144 3438802 = 1 ∧ iter 87 30949217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3438802 ↔ P 30949217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3438802 ≠ iter k 30949217 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2985: u = 1 + 2985*4 = 11941, B = 6878098, arrivals 145/126. -/
theorem cell1_arrivals :
    iter 145 6878098 = 1 ∧ iter 126 61902881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6878098 ↔ P 61902881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6878098 ≠ iter k 61902881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2985: u = 7 + 2985*8 = 23887, B = 13758994, arrivals 89/92. -/
theorem cell2_arrivals :
    iter 89 13758994 = 1 ∧ iter 92 123830945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13758994 ↔ P 123830945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13758994 ≠ iter k 123830945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2985: u = 11 + 2985*16 = 47771, B = 27516178, arrivals 120/63. -/
theorem cell3_arrivals :
    iter 120 27516178 = 1 ∧ iter 63 247645601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27516178 ↔ P 247645601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27516178 ≠ iter k 247645601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2985: u = 19 + 2985*32 = 95539, B = 55030546, arrivals 205/148. -/
theorem cell4_arrivals :
    iter 205 55030546 = 1 ∧ iter 148 495274913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55030546 ↔ P 495274913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55030546 ≠ iter k 495274913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2985: u = 3 + 2985*64 = 191043, B = 110040850, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 110040850 = 1 ∧ iter 130 990367649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110040850 ↔ P 990367649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 74, value 1912268. -/
theorem cell5_meet : iter 74 110040850 = iter 74 990367649 := by
  decide +kernel
/-- Cell 6 at j = 2985: u = 99 + 2985*128 = 382179, B = 220135186, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 220135186 = 1 ∧ iter 131 1981216673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220135186 ↔ P 1981216673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 55784639. -/
theorem cell6_meet : iter 21 220135186 = iter 21 1981216673 := by
  decide +kernel
/-- Cell 7 at j = 2985: u = 35 + 2985*256 = 764195, B = 440176402, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 440176402 = 1 ∧ iter 132 3961587617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440176402 ↔ P 3961587617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 66101015. -/
theorem cell7_meet : iter 17 440176402 = iter 17 3961587617 := by
  decide +kernel
/-- Cell 8 at j = 2985: u = 419 + 2985*512 = 1528739, B = 880553746, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 880553746 = 1 ∧ iter 95 7924983713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880553746 ↔ P 7924983713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 49587077. -/
theorem cell8_meet : iter 20 880553746 = iter 20 7924983713 := by
  decide +kernel
/-- Cell 9 at j = 2985: u = 675 + 2985*1024 = 3057315, B = 1761013522, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1761013522 = 1 ∧ iter 134 15849121697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1761013522 ↔ P 15849121697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 49584431. -/
theorem cell9_meet : iter 21 1761013522 = iter 21 15849121697 := by
  decide +kernel
/-- Cell 10 at j = 2985: u = 163 + 2985*2048 = 6113443, B = 3521343250, arrivals 116/116. -/
theorem cell10_arrivals :
    iter 116 3521343250 = 1 ∧ iter 116 31692089249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3521343250 ↔ P 31692089249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 42, value 8375195. -/
theorem cell10_meet : iter 42 3521343250 = iter 42 31692089249 := by
  decide +kernel
/-- Cell 11 at j = 2985: u = 1187 + 2985*4096 = 12227747, B = 7043182354, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 7043182354 = 1 ∧ iter 155 63388641185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7043182354 ↔ P 63388641185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 83663372. -/
theorem cell11_meet : iter 27 7043182354 = iter 27 63388641185 := by
  decide +kernel
/-- Cell 12 at j = 2985: u = 7331 + 2985*8192 = 24460451, B = 14089219858, arrivals 164/164. -/
theorem cell12_arrivals :
    iter 164 14089219858 = 1 ∧ iter 164 126802978721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14089219858 ↔ P 126802978721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 31808252. -/
theorem cell12_meet : iter 50 14089219858 = iter 50 126802978721 := by
  decide +kernel
/-- Cell 13 at j = 2985: u = 3235 + 2985*16384 = 48909475, B = 28171857682, arrivals 138/203. -/
theorem cell13_arrivals :
    iter 138 28171857682 = 1 ∧ iter 203 253546719137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28171857682 ↔ P 253546719137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28171857682 ≠ iter k 253546719137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2985: u = 11427 + 2985*32768 = 97823907, B = 56346570514, arrivals 215/196. -/
theorem cell14_arrivals :
    iter 215 56346570514 = 1 ∧ iter 196 507119134625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56346570514 ↔ P 507119134625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56346570514 ≠ iter k 507119134625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2985: u = 27811 + 2985*131072 = 391277731, B = 225375973138, arrivals 141/122. -/
theorem cell16_arrivals :
    iter 141 225375973138 = 1 ∧ iter 122 2028383758241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225375973138 ↔ P 2028383758241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 225375973138 ≠ iter k 2028383758241 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2985: u = 224419 + 2985*262144 = 782724259, B = 450849173266, arrivals 169/283. -/
theorem cell17_arrivals :
    iter 169 450849173266 = 1 ∧ iter 283 4057642559393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450849173266 ↔ P 4057642559393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 282, value 2. -/
theorem cell17_meet : iter 282 450849173266 = iter 282 4057642559393 := by
  decide +kernel
/-- Cell 18 at j = 2985: u = 93347 + 2985*524288 = 1565093027, B = 901493583634, arrivals 208/246. -/
theorem cell18_arrivals :
    iter 208 901493583634 = 1 ∧ iter 246 8113442252705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901493583634 ↔ P 8113442252705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 245, value 2. -/
theorem cell18_meet : iter 245 901493583634 = iter 245 8113442252705 := by
  decide +kernel
/-- Cell 28 at j = 2985: u = 409824419 + 2985*452984832 = 1352569547939, B = 779080059612946, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 779080059612946 = 1 ∧ iter 232 7011720536516513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779080059612946 ↔ P 7011720536516513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 244012640636. -/
theorem cell28_meet : iter 37 779080059612946 = iter 37 7011720536516513 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2985: [0, 1, 2, 3, 4, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3438802 ≠ iter k 30949217 ∧
    iter k 6878098 ≠ iter k 61902881 ∧
    iter k 13758994 ≠ iter k 123830945 ∧
    iter k 27516178 ≠ iter k 247645601 ∧
    iter k 55030546 ≠ iter k 495274913 ∧
    iter k 28171857682 ≠ iter k 253546719137 ∧
    iter k 56346570514 ≠ iter k 507119134625 ∧
    iter k 225375973138 ≠ iter k 2028383758241 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2985

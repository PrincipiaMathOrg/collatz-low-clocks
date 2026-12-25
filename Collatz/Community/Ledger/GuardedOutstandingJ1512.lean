set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1512.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1512, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1512 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1512.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1512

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










/-- Cell 0 at j = 1512: u = 0 + 1512*2 = 3024, B = 1741906, arrivals 124/119. -/
theorem cell0_arrivals :
    iter 124 1741906 = 1 ∧ iter 119 15677153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1741906 ↔ P 15677153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1741906 ≠ iter k 15677153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1512: u = 1 + 1512*4 = 6049, B = 3484306, arrivals 117/106. -/
theorem cell1_arrivals :
    iter 117 3484306 = 1 ∧ iter 106 31358753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3484306 ↔ P 31358753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3484306 ≠ iter k 31358753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1512: u = 7 + 1512*8 = 12103, B = 6971410, arrivals 61/88. -/
theorem cell2_arrivals :
    iter 61 6971410 = 1 ∧ iter 88 62742689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6971410 ↔ P 62742689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6971410 ≠ iter k 62742689 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1512: u = 11 + 1512*16 = 24203, B = 13941010, arrivals 108/165. -/
theorem cell3_arrivals :
    iter 108 13941010 = 1 ∧ iter 165 125469089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13941010 ↔ P 125469089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13941010 ≠ iter k 125469089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1512: u = 19 + 1512*32 = 48403, B = 27880210, arrivals 185/185. -/
theorem cell4_arrivals :
    iter 185 27880210 = 1 ∧ iter 185 250921889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27880210 ↔ P 250921889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 353657. -/
theorem cell4_meet : iter 38 27880210 = iter 38 250921889 := by
  decide +kernel
/-- Cell 5 at j = 1512: u = 3 + 1512*64 = 96771, B = 55740178, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 55740178 = 1 ∧ iter 110 501661601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55740178 ↔ P 501661601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 7541930. -/
theorem cell5_meet : iter 33 55740178 = iter 33 501661601 := by
  decide +kernel
/-- Cell 6 at j = 1512: u = 99 + 1512*128 = 193635, B = 111533842, arrivals 111/111. -/
theorem cell6_arrivals :
    iter 111 111533842 = 1 ∧ iter 111 1003804577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111533842 ↔ P 1003804577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 89, value 533. -/
theorem cell6_meet : iter 89 111533842 = iter 89 1003804577 := by
  decide +kernel
/-- Cell 7 at j = 1512: u = 35 + 1512*256 = 387107, B = 222973714, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 222973714 = 1 ∧ iter 123 2006763425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222973714 ↔ P 2006763425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22322549. -/
theorem cell7_meet : iter 16 222973714 = iter 16 2006763425 := by
  decide +kernel
/-- Cell 8 at j = 1512: u = 419 + 1512*512 = 774563, B = 446148370, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 446148370 = 1 ∧ iter 124 4015335329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446148370 ↔ P 4015335329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 33498911. -/
theorem cell8_meet : iter 18 446148370 = iter 18 4015335329 := by
  decide +kernel
/-- Cell 9 at j = 1512: u = 675 + 1512*1024 = 1548963, B = 892202770, arrivals 125/125. -/
theorem cell9_arrivals :
    iter 125 892202770 = 1 ∧ iter 125 8029824929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892202770 ↔ P 8029824929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 28261730. -/
theorem cell9_meet : iter 24 892202770 = iter 24 8029824929 := by
  decide +kernel
/-- Cell 10 at j = 1512: u = 163 + 1512*2048 = 3096739, B = 1783721746, arrivals 153/153. -/
theorem cell10_arrivals :
    iter 153 1783721746 = 1 ∧ iter 153 16053495713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1783721746 ↔ P 16053495713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 85, value 45407. -/
theorem cell10_meet : iter 85 1783721746 = iter 85 16053495713 := by
  decide +kernel
/-- Cell 11 at j = 1512: u = 1187 + 1512*4096 = 6194339, B = 3567939346, arrivals 173/116. -/
theorem cell11_arrivals :
    iter 173 3567939346 = 1 ∧ iter 116 32111454113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3567939346 ↔ P 32111454113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3567939346 ≠ iter k 32111454113 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1512: u = 7331 + 1512*8192 = 12393635, B = 7138733842, arrivals 98/201. -/
theorem cell12_arrivals :
    iter 98 7138733842 = 1 ∧ iter 201 64248604577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7138733842 ↔ P 64248604577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7138733842 ≠ iter k 64248604577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1512: u = 3235 + 1512*16384 = 24775843, B = 14270885650, arrivals 156/121. -/
theorem cell13_arrivals :
    iter 156 14270885650 = 1 ∧ iter 121 128437970849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14270885650 ↔ P 128437970849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14270885650 ≠ iter k 128437970849 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1512: u = 11427 + 1512*32768 = 49556643, B = 28544626450, arrivals 100/100. -/
theorem cell14_arrivals :
    iter 100 28544626450 = 1 ∧ iter 100 256901638049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28544626450 ↔ P 256901638049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 47681876. -/
theorem cell14_meet : iter 33 28544626450 = iter 33 256901638049 := by
  decide +kernel
/-- Cell 16 at j = 1512: u = 27811 + 1512*131072 = 198208675, B = 114168196882, arrivals 197/186. -/
theorem cell16_arrivals :
    iter 197 114168196882 = 1 ∧ iter 186 1027513771937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114168196882 ↔ P 1027513771937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 114168196882 ≠ iter k 1027513771937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1512: u = 224419 + 1512*262144 = 396586147, B = 228433620754, arrivals 125/133. -/
theorem cell17_arrivals :
    iter 125 228433620754 = 1 ∧ iter 133 2055902586785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228433620754 ↔ P 2055902586785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 132, value 2. -/
theorem cell17_meet : iter 132 228433620754 = iter 132 2055902586785 := by
  decide +kernel
/-- Cell 18 at j = 1512: u = 93347 + 1512*524288 = 792816803, B = 456662478610, arrivals 126/126. -/
theorem cell18_arrivals :
    iter 126 456662478610 = 1 ∧ iter 126 4109962307489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456662478610 ↔ P 4109962307489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 84, value 861131. -/
theorem cell18_meet : iter 84 456662478610 = iter 84 4109962307489 := by
  decide +kernel
/-- Cell 28 at j = 1512: u = 409824419 + 1512*452984832 = 685322890403, B = 394745984872210, arrivals 231/131. -/
theorem cell28_arrivals :
    iter 231 394745984872210 = 1 ∧ iter 131 3552713863849889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394745984872210 ↔ P 3552713863849889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 230, value 2. -/
theorem cell28_meet : iter 230 394745984872210 = iter 230 3552713863849889 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1512: [0, 1, 2, 3, 11, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1741906 ≠ iter k 15677153 ∧
    iter k 3484306 ≠ iter k 31358753 ∧
    iter k 6971410 ≠ iter k 62742689 ∧
    iter k 13941010 ≠ iter k 125469089 ∧
    iter k 3567939346 ≠ iter k 32111454113 ∧
    iter k 7138733842 ≠ iter k 64248604577 ∧
    iter k 14270885650 ≠ iter k 128437970849 ∧
    iter k 114168196882 ≠ iter k 1027513771937 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1512

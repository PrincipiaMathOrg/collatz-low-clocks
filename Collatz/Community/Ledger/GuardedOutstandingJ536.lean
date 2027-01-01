set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 536.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 536, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 536 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 536.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ536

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










/-- Cell 0 at j = 536: u = 0 + 536*2 = 1072, B = 617554, arrivals 178/108. -/
theorem cell0_arrivals :
    iter 178 617554 = 1 ∧ iter 108 5557985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617554 ↔ P 5557985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 177, value 2. -/
theorem cell0_meet : iter 177 617554 = iter 177 5557985 := by
  decide +kernel
/-- Cell 1 at j = 536: u = 1 + 536*4 = 2145, B = 1235602, arrivals 95/114. -/
theorem cell1_arrivals :
    iter 95 1235602 = 1 ∧ iter 114 11120417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235602 ↔ P 11120417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1235602 ≠ iter k 11120417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 536: u = 7 + 536*8 = 4295, B = 2474002, arrivals 88/153. -/
theorem cell2_arrivals :
    iter 88 2474002 = 1 ∧ iter 153 22266017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2474002 ↔ P 22266017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2474002 ≠ iter k 22266017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 536: u = 11 + 536*16 = 8587, B = 4946194, arrivals 162/162. -/
theorem cell3_arrivals :
    iter 162 4946194 = 1 ∧ iter 162 44515745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4946194 ↔ P 44515745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 2258705. -/
theorem cell3_meet : iter 36 4946194 = iter 36 44515745 := by
  decide +kernel
/-- Cell 4 at j = 536: u = 19 + 536*32 = 17171, B = 9890578, arrivals 79/79. -/
theorem cell4_arrivals :
    iter 79 9890578 = 1 ∧ iter 79 89015201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9890578 ↔ P 89015201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 1879787. -/
theorem cell4_meet : iter 23 9890578 = iter 23 89015201 := by
  decide +kernel
/-- Cell 5 at j = 536: u = 3 + 536*64 = 34307, B = 19760914, arrivals 156/64. -/
theorem cell5_arrivals :
    iter 156 19760914 = 1 ∧ iter 64 177848225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19760914 ↔ P 177848225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 155, value 2. -/
theorem cell5_meet : iter 155 19760914 = iter 155 177848225 := by
  decide +kernel
/-- Cell 6 at j = 536: u = 99 + 536*128 = 68707, B = 39575314, arrivals 138/146. -/
theorem cell6_arrivals :
    iter 138 39575314 = 1 ∧ iter 146 356177825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39575314 ↔ P 356177825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 145, value 2. -/
theorem cell6_meet : iter 145 39575314 = iter 145 356177825 := by
  decide +kernel
/-- Cell 7 at j = 536: u = 35 + 536*256 = 137251, B = 79056658, arrivals 82/82. -/
theorem cell7_arrivals :
    iter 82 79056658 = 1 ∧ iter 82 711509921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79056658 ↔ P 711509921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7914593. -/
theorem cell7_meet : iter 16 79056658 = iter 16 711509921 := by
  decide +kernel
/-- Cell 8 at j = 536: u = 419 + 536*512 = 274851, B = 158314258, arrivals 159/159. -/
theorem cell8_arrivals :
    iter 159 158314258 = 1 ∧ iter 159 1424828321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158314258 ↔ P 1424828321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 11886977. -/
theorem cell8_meet : iter 18 158314258 = iter 18 1424828321 := by
  decide +kernel
/-- Cell 9 at j = 536: u = 675 + 536*1024 = 549539, B = 316534546, arrivals 168/103. -/
theorem cell9_arrivals :
    iter 168 316534546 = 1 ∧ iter 103 2848810913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316534546 ↔ P 2848810913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 316534546 ≠ iter k 2848810913 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 536: u = 163 + 536*2048 = 1097891, B = 632385298, arrivals 66/150. -/
theorem cell10_arrivals :
    iter 66 632385298 = 1 ∧ iter 150 5691467681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632385298 ↔ P 5691467681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 149, value 2. -/
theorem cell10_meet : iter 149 632385298 = iter 149 5691467681 := by
  decide +kernel
/-- Cell 11 at j = 536: u = 1187 + 536*4096 = 2196643, B = 1265266450, arrivals 89/151. -/
theorem cell11_arrivals :
    iter 89 1265266450 = 1 ∧ iter 151 11387398049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1265266450 ↔ P 11387398049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 1265266450 = iter 150 11387398049 := by
  decide +kernel
/-- Cell 12 at j = 536: u = 7331 + 536*8192 = 4398243, B = 2533388050, arrivals 144/106. -/
theorem cell12_arrivals :
    iter 144 2533388050 = 1 ∧ iter 106 22800492449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2533388050 ↔ P 22800492449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 143, value 2. -/
theorem cell12_meet : iter 143 2533388050 = iter 143 22800492449 := by
  decide +kernel
/-- Cell 13 at j = 536: u = 3235 + 536*16384 = 8785059, B = 5060194066, arrivals 164/153. -/
theorem cell13_arrivals :
    iter 164 5060194066 = 1 ∧ iter 153 45541746593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5060194066 ↔ P 45541746593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5060194066 ≠ iter k 45541746593 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 536: u = 11427 + 536*32768 = 17575075, B = 10123243282, arrivals 154/122. -/
theorem cell14_arrivals :
    iter 154 10123243282 = 1 ∧ iter 122 91109189537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10123243282 ↔ P 91109189537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 2. -/
theorem cell14_meet : iter 153 10123243282 = iter 153 91109189537 := by
  decide +kernel
/-- Cell 16 at j = 536: u = 27811 + 536*131072 = 70282403, B = 40482664210, arrivals 110/110. -/
theorem cell16_arrivals :
    iter 110 40482664210 = 1 ∧ iter 110 364343977889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40482664210 ↔ P 364343977889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 8568272. -/
theorem cell16_meet : iter 55 40482664210 = iter 55 364343977889 := by
  decide +kernel
/-- Cell 17 at j = 536: u = 224419 + 536*262144 = 140733603, B = 81062555410, arrivals 141/157. -/
theorem cell17_arrivals :
    iter 141 81062555410 = 1 ∧ iter 157 729562998689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81062555410 ↔ P 729562998689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 2. -/
theorem cell17_meet : iter 156 81062555410 = iter 156 729562998689 := by
  decide +kernel
/-- Cell 18 at j = 536: u = 93347 + 536*524288 = 281111715, B = 161920347922, arrivals 150/150. -/
theorem cell18_arrivals :
    iter 150 161920347922 = 1 ∧ iter 150 1457283131297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161920347922 ↔ P 1457283131297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 564131. -/
theorem cell18_meet : iter 53 161920347922 = iter 53 1457283131297 := by
  decide +kernel
/-- Cell 28 at j = 536: u = 409824419 + 536*452984832 = 243209694371, B = 140088783957778, arrivals 220/220. -/
theorem cell28_arrivals :
    iter 220 140088783957778 = 1 ∧ iter 220 1260799055620001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140088783957778 ↔ P 1260799055620001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 37020935351. -/
theorem cell28_meet : iter 42 140088783957778 = iter 42 1260799055620001 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 536: [1, 2, 9, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1235602 ≠ iter k 11120417 ∧
    iter k 2474002 ≠ iter k 22266017 ∧
    iter k 316534546 ≠ iter k 2848810913 ∧
    iter k 5060194066 ≠ iter k 45541746593 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ536

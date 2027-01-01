set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1888.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1888, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1888 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1888.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1888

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










/-- Cell 0 at j = 1888: u = 0 + 1888*2 = 3776, B = 2175058, arrivals 99/121. -/
theorem cell0_arrivals :
    iter 99 2175058 = 1 ∧ iter 121 19575521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2175058 ↔ P 19575521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 120, value 2. -/
theorem cell0_meet : iter 120 2175058 = iter 120 19575521 := by
  decide +kernel
/-- Cell 1 at j = 1888: u = 1 + 1888*4 = 7553, B = 4350610, arrivals 81/100. -/
theorem cell1_arrivals :
    iter 81 4350610 = 1 ∧ iter 100 39155489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4350610 ↔ P 39155489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4350610 ≠ iter k 39155489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1888: u = 7 + 1888*8 = 15111, B = 8704018, arrivals 66/85. -/
theorem cell2_arrivals :
    iter 66 8704018 = 1 ∧ iter 85 78336161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8704018 ↔ P 78336161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8704018 ≠ iter k 78336161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1888: u = 11 + 1888*16 = 30219, B = 17406226, arrivals 83/121. -/
theorem cell3_arrivals :
    iter 83 17406226 = 1 ∧ iter 121 156656033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17406226 ↔ P 156656033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 2. -/
theorem cell3_meet : iter 120 17406226 = iter 120 156656033 := by
  decide +kernel
/-- Cell 4 at j = 1888: u = 19 + 1888*32 = 60435, B = 34810642, arrivals 122/179. -/
theorem cell4_arrivals :
    iter 122 34810642 = 1 ∧ iter 179 313295777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34810642 ↔ P 313295777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34810642 ≠ iter k 313295777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1888: u = 3 + 1888*64 = 120835, B = 69601042, arrivals 126/126. -/
theorem cell5_arrivals :
    iter 126 69601042 = 1 ∧ iter 126 626409377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69601042 ↔ P 626409377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 11758439. -/
theorem cell5_meet : iter 20 69601042 = iter 20 626409377 := by
  decide +kernel
/-- Cell 6 at j = 1888: u = 99 + 1888*128 = 241763, B = 139255570, arrivals 89/124. -/
theorem cell6_arrivals :
    iter 89 139255570 = 1 ∧ iter 124 1253300129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139255570 ↔ P 1253300129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 139255570 ≠ iter k 1253300129 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1888: u = 35 + 1888*256 = 483363, B = 278417170, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 278417170 = 1 ∧ iter 136 2505754529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278417170 ↔ P 2505754529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27873155. -/
theorem cell7_meet : iter 16 278417170 = iter 16 2505754529 := by
  decide +kernel
/-- Cell 8 at j = 1888: u = 419 + 1888*512 = 967075, B = 557035282, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 557035282 = 1 ∧ iter 88 5013317537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557035282 ↔ P 5013317537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 41824820. -/
theorem cell8_meet : iter 18 557035282 = iter 18 5013317537 := by
  decide +kernel
/-- Cell 9 at j = 1888: u = 675 + 1888*1024 = 1933987, B = 1113976594, arrivals 92/127. -/
theorem cell9_arrivals :
    iter 92 1113976594 = 1 ∧ iter 127 10025789345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1113976594 ↔ P 10025789345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1113976594 ≠ iter k 10025789345 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1888: u = 163 + 1888*2048 = 3866787, B = 2227269394, arrivals 90/128. -/
theorem cell10_arrivals :
    iter 90 2227269394 = 1 ∧ iter 128 20045424545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2227269394 ↔ P 20045424545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 2. -/
theorem cell10_meet : iter 127 2227269394 = iter 127 20045424545 := by
  decide +kernel
/-- Cell 11 at j = 1888: u = 1187 + 1888*4096 = 7734435, B = 4455034642, arrivals 110/110. -/
theorem cell11_arrivals :
    iter 110 4455034642 = 1 ∧ iter 110 40095311777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4455034642 ↔ P 40095311777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 80, value 4979. -/
theorem cell11_meet : iter 80 4455034642 = iter 80 40095311777 := by
  decide +kernel
/-- Cell 12 at j = 1888: u = 7331 + 1888*8192 = 15473827, B = 8912924434, arrivals 130/133. -/
theorem cell12_arrivals :
    iter 130 8912924434 = 1 ∧ iter 133 80216319905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8912924434 ↔ P 80216319905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8912924434 ≠ iter k 80216319905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1888: u = 3235 + 1888*16384 = 30936227, B = 17819266834, arrivals 131/93. -/
theorem cell13_arrivals :
    iter 131 17819266834 = 1 ∧ iter 93 160373401505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17819266834 ↔ P 160373401505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 130, value 2. -/
theorem cell13_meet : iter 130 17819266834 = iter 130 160373401505 := by
  decide +kernel
/-- Cell 14 at j = 1888: u = 11427 + 1888*32768 = 61877411, B = 35641388818, arrivals 132/113. -/
theorem cell14_arrivals :
    iter 132 35641388818 = 1 ∧ iter 113 320772499361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35641388818 ↔ P 320772499361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35641388818 ≠ iter k 320772499361 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1888: u = 27811 + 1888*131072 = 247491747, B = 142555246354, arrivals 115/115. -/
theorem cell16_arrivals :
    iter 115 142555246354 = 1 ∧ iter 115 1282997217185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142555246354 ↔ P 1282997217185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 51, value 5959946. -/
theorem cell16_meet : iter 51 142555246354 = iter 51 1282997217185 := by
  decide +kernel
/-- Cell 17 at j = 1888: u = 224419 + 1888*262144 = 495152291, B = 285207719698, arrivals 135/146. -/
theorem cell17_arrivals :
    iter 135 285207719698 = 1 ∧ iter 146 2566869477281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285207719698 ↔ P 2566869477281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 285207719698 ≠ iter k 2566869477281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1888: u = 93347 + 1888*524288 = 989949091, B = 570210676498, arrivals 193/193. -/
theorem cell18_arrivals :
    iter 193 570210676498 = 1 ∧ iter 193 5131896088481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570210676498 ↔ P 5131896088481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 63, value 1414298. -/
theorem cell18_meet : iter 63 570210676498 = iter 63 5131896088481 := by
  decide +kernel
/-- Cell 28 at j = 1888: u = 409824419 + 1888*452984832 = 855645187235, B = 492851627847442, arrivals 171/244. -/
theorem cell28_arrivals :
    iter 171 492851627847442 = 1 ∧ iter 244 4435664650626977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492851627847442 ↔ P 4435664650626977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 492851627847442 ≠ iter k 4435664650626977 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1888: [1, 2, 4, 6, 9, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4350610 ≠ iter k 39155489 ∧
    iter k 8704018 ≠ iter k 78336161 ∧
    iter k 34810642 ≠ iter k 313295777 ∧
    iter k 139255570 ≠ iter k 1253300129 ∧
    iter k 1113976594 ≠ iter k 10025789345 ∧
    iter k 8912924434 ≠ iter k 80216319905 ∧
    iter k 35641388818 ≠ iter k 320772499361 ∧
    iter k 285207719698 ≠ iter k 2566869477281 ∧
    iter k 492851627847442 ≠ iter k 4435664650626977 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1888

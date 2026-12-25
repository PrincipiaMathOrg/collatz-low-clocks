set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1138.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1138, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1138 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1138.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1138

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










/-- Cell 0 at j = 1138: u = 0 + 1138*2 = 2276, B = 1311058, arrivals 76/98. -/
theorem cell0_arrivals :
    iter 76 1311058 = 1 ∧ iter 98 11799521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1311058 ↔ P 11799521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 1311058 = iter 97 11799521 := by
  decide +kernel
/-- Cell 1 at j = 1138: u = 1 + 1138*4 = 4553, B = 2622610, arrivals 169/169. -/
theorem cell1_arrivals :
    iter 169 2622610 = 1 ∧ iter 169 23603489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2622610 ↔ P 23603489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 166151. -/
theorem cell1_meet : iter 23 2622610 = iter 23 23603489 := by
  decide +kernel
/-- Cell 2 at j = 1138: u = 7 + 1138*8 = 9111, B = 5248018, arrivals 86/78. -/
theorem cell2_arrivals :
    iter 86 5248018 = 1 ∧ iter 78 47232161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5248018 ↔ P 47232161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 85, value 2. -/
theorem cell2_meet : iter 85 5248018 = iter 85 47232161 := by
  decide +kernel
/-- Cell 3 at j = 1138: u = 11 + 1138*16 = 18219, B = 10494226, arrivals 190/101. -/
theorem cell3_arrivals :
    iter 190 10494226 = 1 ∧ iter 101 94448033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10494226 ↔ P 94448033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10494226 ≠ iter k 94448033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1138: u = 19 + 1138*32 = 36435, B = 20986642, arrivals 88/107. -/
theorem cell4_arrivals :
    iter 88 20986642 = 1 ∧ iter 107 188879777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20986642 ↔ P 188879777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20986642 ≠ iter k 188879777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1138: u = 3 + 1138*64 = 72835, B = 41953042, arrivals 211/165. -/
theorem cell5_arrivals :
    iter 211 41953042 = 1 ∧ iter 165 377577377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41953042 ↔ P 377577377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 210, value 2. -/
theorem cell5_meet : iter 210 41953042 = iter 210 377577377 := by
  decide +kernel
/-- Cell 6 at j = 1138: u = 99 + 1138*128 = 145763, B = 83959570, arrivals 120/109. -/
theorem cell6_arrivals :
    iter 120 83959570 = 1 ∧ iter 109 755636129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83959570 ↔ P 755636129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 83959570 ≠ iter k 755636129 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1138: u = 35 + 1138*256 = 291363, B = 167825170, arrivals 121/137. -/
theorem cell7_arrivals :
    iter 121 167825170 = 1 ∧ iter 137 1510426529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167825170 ↔ P 1510426529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 167825170 = iter 136 1510426529 := by
  decide +kernel
/-- Cell 8 at j = 1138: u = 419 + 1138*512 = 583075, B = 335851282, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 335851282 = 1 ∧ iter 130 3022661537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335851282 ↔ P 3022661537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 56738900. -/
theorem cell8_meet : iter 20 335851282 = iter 20 3022661537 := by
  decide +kernel
/-- Cell 9 at j = 1138: u = 675 + 1138*1024 = 1165987, B = 671608594, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 671608594 = 1 ∧ iter 188 6044477345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671608594 ↔ P 6044477345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 204462083. -/
theorem cell9_meet : iter 35 671608594 = iter 35 6044477345 := by
  decide +kernel
/-- Cell 10 at j = 1138: u = 163 + 1138*2048 = 2330787, B = 1342533394, arrivals 108/170. -/
theorem cell10_arrivals :
    iter 108 1342533394 = 1 ∧ iter 170 12082800545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1342533394 ↔ P 12082800545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 1342533394 = iter 169 12082800545 := by
  decide +kernel
/-- Cell 11 at j = 1138: u = 1187 + 1138*4096 = 4662435, B = 2685562642, arrivals 133/190. -/
theorem cell11_arrivals :
    iter 133 2685562642 = 1 ∧ iter 190 24170063777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2685562642 ↔ P 24170063777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2685562642 ≠ iter k 24170063777 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1138: u = 7331 + 1138*8192 = 9329827, B = 5373980434, arrivals 88/126. -/
theorem cell12_arrivals :
    iter 88 5373980434 = 1 ∧ iter 126 48365823905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5373980434 ↔ P 48365823905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 2. -/
theorem cell12_meet : iter 125 5373980434 = iter 125 48365823905 := by
  decide +kernel
/-- Cell 13 at j = 1138: u = 3235 + 1138*16384 = 18648227, B = 10741378834, arrivals 192/192. -/
theorem cell13_arrivals :
    iter 192 10741378834 = 1 ∧ iter 192 96672409505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10741378834 ↔ P 96672409505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 32, value 107656499. -/
theorem cell13_meet : iter 32 10741378834 = iter 32 96672409505 := by
  decide +kernel
/-- Cell 14 at j = 1138: u = 11427 + 1138*32768 = 37301411, B = 21485612818, arrivals 228/228. -/
theorem cell14_arrivals :
    iter 228 21485612818 = 1 ∧ iter 228 193370515361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21485612818 ↔ P 193370515361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 10779239. -/
theorem cell14_meet : iter 49 21485612818 = iter 49 193370515361 := by
  decide +kernel
/-- Cell 16 at j = 1138: u = 27811 + 1138*131072 = 149187747, B = 85932142354, arrivals 149/241. -/
theorem cell16_arrivals :
    iter 149 85932142354 = 1 ∧ iter 241 773389281185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85932142354 ↔ P 773389281185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 240, value 2. -/
theorem cell16_meet : iter 240 85932142354 = iter 240 773389281185 := by
  decide +kernel
/-- Cell 17 at j = 1138: u = 224419 + 1138*262144 = 298544291, B = 171961511698, arrivals 115/199. -/
theorem cell17_arrivals :
    iter 115 171961511698 = 1 ∧ iter 199 1547653605281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171961511698 ↔ P 1547653605281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 171961511698 = iter 198 1547653605281 := by
  decide +kernel
/-- Cell 18 at j = 1138: u = 93347 + 1138*524288 = 596733091, B = 343718260498, arrivals 289/148. -/
theorem cell18_arrivals :
    iter 289 343718260498 = 1 ∧ iter 148 3093464344481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343718260498 ↔ P 3093464344481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 343718260498 ≠ iter k 3093464344481 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1138: u = 409824419 + 1138*452984832 = 515906563235, B = 297162180423442, arrivals 321/294. -/
theorem cell28_arrivals :
    iter 321 297162180423442 = 1 ∧ iter 294 2674459623810977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297162180423442 ↔ P 2674459623810977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 297162180423442 ≠ iter k 2674459623810977 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1138: [3, 4, 6, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10494226 ≠ iter k 94448033 ∧
    iter k 20986642 ≠ iter k 188879777 ∧
    iter k 83959570 ≠ iter k 755636129 ∧
    iter k 2685562642 ≠ iter k 24170063777 ∧
    iter k 343718260498 ≠ iter k 3093464344481 ∧
    iter k 297162180423442 ≠ iter k 2674459623810977 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1138

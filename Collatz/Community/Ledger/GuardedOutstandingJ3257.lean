set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3257.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3257, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3257 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3257.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3257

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










/-- Cell 0 at j = 3257: u = 0 + 3257*2 = 6514, B = 3752146, arrivals 114/133. -/
theorem cell0_arrivals :
    iter 114 3752146 = 1 ∧ iter 133 33769313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3752146 ↔ P 33769313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3752146 ≠ iter k 33769313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3257: u = 1 + 3257*4 = 13029, B = 7504786, arrivals 58/123. -/
theorem cell1_arrivals :
    iter 58 7504786 = 1 ∧ iter 123 67543073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7504786 ↔ P 67543073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7504786 ≠ iter k 67543073 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3257: u = 7 + 3257*8 = 26063, B = 15012370, arrivals 124/92. -/
theorem cell2_arrivals :
    iter 124 15012370 = 1 ∧ iter 92 135111329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15012370 ↔ P 135111329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15012370 = iter 123 135111329 := by
  decide +kernel
/-- Cell 3 at j = 3257: u = 11 + 3257*16 = 52123, B = 30022930, arrivals 93/155. -/
theorem cell3_arrivals :
    iter 93 30022930 = 1 ∧ iter 155 270206369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30022930 ↔ P 270206369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 30022930 = iter 154 270206369 := by
  decide +kernel
/-- Cell 4 at j = 3257: u = 19 + 3257*32 = 104243, B = 60044050, arrivals 156/80. -/
theorem cell4_arrivals :
    iter 156 60044050 = 1 ∧ iter 80 540396449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60044050 ↔ P 540396449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 60044050 = iter 155 540396449 := by
  decide +kernel
/-- Cell 5 at j = 3257: u = 3 + 3257*64 = 208451, B = 120067858, arrivals 184/138. -/
theorem cell5_arrivals :
    iter 184 120067858 = 1 ∧ iter 138 1080610721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120067858 ↔ P 1080610721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 183, value 2. -/
theorem cell5_meet : iter 183 120067858 = iter 183 1080610721 := by
  decide +kernel
/-- Cell 6 at j = 3257: u = 99 + 3257*128 = 416995, B = 240189202, arrivals 63/63. -/
theorem cell6_arrivals :
    iter 63 240189202 = 1 ∧ iter 63 2161702817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240189202 ↔ P 2161702817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 27051797. -/
theorem cell6_meet : iter 19 240189202 = iter 19 2161702817 := by
  decide +kernel
/-- Cell 7 at j = 3257: u = 35 + 3257*256 = 833827, B = 480284434, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 480284434 = 1 ∧ iter 148 4322559905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480284434 ↔ P 4322559905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 72124013. -/
theorem cell7_meet : iter 17 480284434 = iter 17 4322559905 := by
  decide +kernel
/-- Cell 8 at j = 3257: u = 419 + 3257*512 = 1668003, B = 960769810, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 960769810 = 1 ∧ iter 103 8646928289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960769810 ↔ P 8646928289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 451379. -/
theorem cell8_meet : iter 38 960769810 = iter 38 8646928289 := by
  decide +kernel
/-- Cell 9 at j = 3257: u = 675 + 3257*1024 = 3335843, B = 1921445650, arrivals 85/161. -/
theorem cell9_arrivals :
    iter 85 1921445650 = 1 ∧ iter 161 17293010849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1921445650 ↔ P 17293010849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 1921445650 = iter 160 17293010849 := by
  decide +kernel
/-- Cell 10 at j = 3257: u = 163 + 3257*2048 = 6670499, B = 3842207506, arrivals 86/132. -/
theorem cell10_arrivals :
    iter 86 3842207506 = 1 ∧ iter 132 34579867553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3842207506 ↔ P 34579867553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 3842207506 = iter 131 34579867553 := by
  decide +kernel
/-- Cell 11 at j = 3257: u = 1187 + 3257*4096 = 13341859, B = 7684910866, arrivals 163/209. -/
theorem cell11_arrivals :
    iter 163 7684910866 = 1 ∧ iter 209 69164197793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7684910866 ↔ P 69164197793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 7684910866 = iter 208 69164197793 := by
  decide +kernel
/-- Cell 12 at j = 3257: u = 7331 + 3257*8192 = 26688675, B = 15372676882, arrivals 102/102. -/
theorem cell12_arrivals :
    iter 102 15372676882 = 1 ∧ iter 102 138354091937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15372676882 ↔ P 138354091937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 73, value 3017. -/
theorem cell12_meet : iter 73 15372676882 = iter 73 138354091937 := by
  decide +kernel
/-- Cell 13 at j = 3257: u = 3235 + 3257*16384 = 53365923, B = 30738771730, arrivals 103/154. -/
theorem cell13_arrivals :
    iter 103 30738771730 = 1 ∧ iter 154 276648945569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30738771730 ↔ P 276648945569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30738771730 ≠ iter k 276648945569 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3257: u = 11427 + 3257*32768 = 106736803, B = 61480398610, arrivals 220/193. -/
theorem cell14_arrivals :
    iter 220 61480398610 = 1 ∧ iter 193 553323587489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61480398610 ↔ P 553323587489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61480398610 ≠ iter k 553323587489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3257: u = 27811 + 3257*131072 = 426929315, B = 245911285522, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 245911285522 = 1 ∧ iter 157 2213201569697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245911285522 ↔ P 2213201569697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 410778236. -/
theorem cell16_meet : iter 33 245911285522 = iter 33 2213201569697 := by
  decide +kernel
/-- Cell 17 at j = 3257: u = 224419 + 3257*262144 = 854027427, B = 491919798034, arrivals 261/261. -/
theorem cell17_arrivals :
    iter 261 491919798034 = 1 ∧ iter 261 4427278182305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491919798034 ↔ P 4427278182305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 64, value 16471514. -/
theorem cell17_meet : iter 64 491919798034 = iter 64 4427278182305 := by
  decide +kernel
/-- Cell 18 at j = 3257: u = 93347 + 3257*524288 = 1707699363, B = 983634833170, arrivals 108/216. -/
theorem cell18_arrivals :
    iter 108 983634833170 = 1 ∧ iter 216 8852713498529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983634833170 ↔ P 8852713498529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 983634833170 = iter 215 8852713498529 := by
  decide +kernel
/-- Cell 28 at j = 3257: u = 409824419 + 3257*452984832 = 1475781422243, B = 850050099212050, arrivals 305/286. -/
theorem cell28_arrivals :
    iter 305 850050099212050 = 1 ∧ iter 286 7650450892908449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850050099212050 ↔ P 7650450892908449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 850050099212050 ≠ iter k 7650450892908449 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3257: [0, 1, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3752146 ≠ iter k 33769313 ∧
    iter k 7504786 ≠ iter k 67543073 ∧
    iter k 30738771730 ≠ iter k 276648945569 ∧
    iter k 61480398610 ≠ iter k 553323587489 ∧
    iter k 850050099212050 ≠ iter k 7650450892908449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3257

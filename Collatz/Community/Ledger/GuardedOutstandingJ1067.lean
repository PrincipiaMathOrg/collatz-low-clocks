set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1067.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1067, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1067 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1067.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1067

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










/-- Cell 0 at j = 1067: u = 0 + 1067*2 = 2134, B = 1229266, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 1229266 = 1 ∧ iter 95 11063393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1229266 ↔ P 11063393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 68, value 209. -/
theorem cell0_meet : iter 68 1229266 = iter 68 11063393 := by
  decide +kernel
/-- Cell 1 at j = 1067: u = 1 + 1067*4 = 4269, B = 2459026, arrivals 58/61. -/
theorem cell1_arrivals :
    iter 58 2459026 = 1 ∧ iter 61 22131233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2459026 ↔ P 22131233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2459026 ≠ iter k 22131233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1067: u = 7 + 1067*8 = 8543, B = 4920850, arrivals 154/116. -/
theorem cell2_arrivals :
    iter 154 4920850 = 1 ∧ iter 116 44287649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4920850 ↔ P 44287649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 4920850 = iter 153 44287649 := by
  decide +kernel
/-- Cell 3 at j = 1067: u = 11 + 1067*16 = 17083, B = 9839890, arrivals 136/144. -/
theorem cell3_arrivals :
    iter 136 9839890 = 1 ∧ iter 144 88559009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9839890 ↔ P 88559009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 9839890 = iter 143 88559009 := by
  decide +kernel
/-- Cell 4 at j = 1067: u = 19 + 1067*32 = 34163, B = 19677970, arrivals 137/99. -/
theorem cell4_arrivals :
    iter 137 19677970 = 1 ∧ iter 99 177101729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19677970 ↔ P 177101729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 19677970 = iter 136 177101729 := by
  decide +kernel
/-- Cell 5 at j = 1067: u = 3 + 1067*64 = 68291, B = 39335698, arrivals 114/138. -/
theorem cell5_arrivals :
    iter 114 39335698 = 1 ∧ iter 138 354021281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39335698 ↔ P 354021281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 39335698 = iter 137 354021281 := by
  decide +kernel
/-- Cell 6 at j = 1067: u = 99 + 1067*128 = 136675, B = 78724882, arrivals 139/158. -/
theorem cell6_arrivals :
    iter 139 78724882 = 1 ∧ iter 158 708523937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78724882 ↔ P 708523937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 78724882 ≠ iter k 708523937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1067: u = 35 + 1067*256 = 273187, B = 157355794, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 157355794 = 1 ∧ iter 102 1416202145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157355794 ↔ P 1416202145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 79751324. -/
theorem cell7_meet : iter 20 157355794 = iter 20 1416202145 := by
  decide +kernel
/-- Cell 8 at j = 1067: u = 419 + 1067*512 = 546723, B = 314912530, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 314912530 = 1 ∧ iter 141 2834212769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314912530 ↔ P 2834212769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 75, value 47. -/
theorem cell8_meet : iter 75 314912530 = iter 75 2834212769 := by
  decide +kernel
/-- Cell 9 at j = 1067: u = 675 + 1067*1024 = 1093283, B = 629731090, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 629731090 = 1 ∧ iter 142 5667579809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629731090 ↔ P 5667579809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 76, value 47. -/
theorem cell9_meet : iter 76 629731090 = iter 76 5667579809 := by
  decide +kernel
/-- Cell 10 at j = 1067: u = 163 + 1067*2048 = 2185379, B = 1258778386, arrivals 105/124. -/
theorem cell10_arrivals :
    iter 105 1258778386 = 1 ∧ iter 124 11329005473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1258778386 ↔ P 11329005473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1258778386 ≠ iter k 11329005473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1067: u = 1187 + 1067*4096 = 4371619, B = 2518052626, arrivals 144/152. -/
theorem cell11_arrivals :
    iter 144 2518052626 = 1 ∧ iter 152 22662473633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2518052626 ↔ P 22662473633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 2518052626 = iter 151 22662473633 := by
  decide +kernel
/-- Cell 12 at j = 1067: u = 7331 + 1067*8192 = 8748195, B = 5038960402, arrivals 164/164. -/
theorem cell12_arrivals :
    iter 164 5038960402 = 1 ∧ iter 164 45350643617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5038960402 ↔ P 45350643617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 20. -/
theorem cell12_meet : iter 158 5038960402 = iter 158 45350643617 := by
  decide +kernel
/-- Cell 13 at j = 1067: u = 3235 + 1067*16384 = 17484963, B = 10071338770, arrivals 192/222. -/
theorem cell13_arrivals :
    iter 192 10071338770 = 1 ∧ iter 222 90642048929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10071338770 ↔ P 90642048929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 10071338770 = iter 221 90642048929 := by
  decide +kernel
/-- Cell 14 at j = 1067: u = 11427 + 1067*32768 = 34974883, B = 20145532690, arrivals 123/223. -/
theorem cell14_arrivals :
    iter 123 20145532690 = 1 ∧ iter 223 181309794209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20145532690 ↔ P 181309794209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 222, value 2. -/
theorem cell14_meet : iter 222 20145532690 = iter 222 181309794209 := by
  decide +kernel
/-- Cell 16 at j = 1067: u = 27811 + 1067*131072 = 139881635, B = 80571821842, arrivals 141/103. -/
theorem cell16_arrivals :
    iter 141 80571821842 = 1 ∧ iter 103 725146396577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80571821842 ↔ P 725146396577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 140, value 2. -/
theorem cell16_meet : iter 140 80571821842 = iter 140 725146396577 := by
  decide +kernel
/-- Cell 17 at j = 1067: u = 224419 + 1067*262144 = 279932067, B = 161240870674, arrivals 126/199. -/
theorem cell17_arrivals :
    iter 126 161240870674 = 1 ∧ iter 199 1451167836065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161240870674 ↔ P 1451167836065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 161240870674 ≠ iter k 1451167836065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1067: u = 93347 + 1067*524288 = 559508643, B = 322276978450, arrivals 113/216. -/
theorem cell18_arrivals :
    iter 113 322276978450 = 1 ∧ iter 216 2900492806049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322276978450 ↔ P 2900492806049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 322276978450 ≠ iter k 2900492806049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1067: u = 409824419 + 1067*452984832 = 483744640163, B = 278636912733970, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 278636912733970 = 1 ∧ iter 167 2507732214605729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278636912733970 ↔ P 2507732214605729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 98179633811. -/
theorem cell28_meet : iter 40 278636912733970 = iter 40 2507732214605729 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1067: [1, 6, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2459026 ≠ iter k 22131233 ∧
    iter k 78724882 ≠ iter k 708523937 ∧
    iter k 1258778386 ≠ iter k 11329005473 ∧
    iter k 161240870674 ≠ iter k 1451167836065 ∧
    iter k 322276978450 ≠ iter k 2900492806049 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1067

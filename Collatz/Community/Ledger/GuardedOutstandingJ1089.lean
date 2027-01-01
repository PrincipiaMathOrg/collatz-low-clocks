set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1089.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1089, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1089 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1089.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1089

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










/-- Cell 0 at j = 1089: u = 0 + 1089*2 = 2178, B = 1254610, arrivals 133/122. -/
theorem cell0_arrivals :
    iter 133 1254610 = 1 ∧ iter 122 11291489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1254610 ↔ P 11291489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1254610 ≠ iter k 11291489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1089: u = 1 + 1089*4 = 4357, B = 2509714, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 2509714 = 1 ∧ iter 77 22587425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2509714 ↔ P 22587425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 11180. -/
theorem cell1_meet : iter 30 2509714 = iter 30 22587425 := by
  decide +kernel
/-- Cell 2 at j = 1089: u = 7 + 1089*8 = 8719, B = 5022226, arrivals 78/92. -/
theorem cell2_arrivals :
    iter 78 5022226 = 1 ∧ iter 92 45200033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5022226 ↔ P 45200033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 2. -/
theorem cell2_meet : iter 91 5022226 = iter 91 45200033 := by
  decide +kernel
/-- Cell 3 at j = 1089: u = 11 + 1089*16 = 17435, B = 10042642, arrivals 109/136. -/
theorem cell3_arrivals :
    iter 109 10042642 = 1 ∧ iter 136 90383777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10042642 ↔ P 90383777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10042642 ≠ iter k 90383777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1089: u = 19 + 1089*32 = 34867, B = 20083474, arrivals 183/107. -/
theorem cell4_arrivals :
    iter 183 20083474 = 1 ∧ iter 107 180751265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20083474 ↔ P 180751265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 20083474 = iter 182 180751265 := by
  decide +kernel
/-- Cell 5 at j = 1089: u = 3 + 1089*64 = 69699, B = 40146706, arrivals 146/138. -/
theorem cell5_arrivals :
    iter 146 40146706 = 1 ∧ iter 138 361320353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40146706 ↔ P 361320353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 40146706 = iter 145 361320353 := by
  decide +kernel
/-- Cell 6 at j = 1089: u = 99 + 1089*128 = 139491, B = 80346898, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 80346898 = 1 ∧ iter 112 723122081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80346898 ↔ P 723122081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 1610570. -/
theorem cell6_meet : iter 31 80346898 = iter 31 723122081 := by
  decide +kernel
/-- Cell 7 at j = 1089: u = 35 + 1089*256 = 278819, B = 160599826, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 160599826 = 1 ∧ iter 113 1445398433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160599826 ↔ P 1445398433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 24117176. -/
theorem cell7_meet : iter 17 160599826 = iter 17 1445398433 := by
  decide +kernel
/-- Cell 8 at j = 1089: u = 419 + 1089*512 = 557987, B = 321400594, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 321400594 = 1 ∧ iter 133 2892605345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321400594 ↔ P 2892605345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 61084793. -/
theorem cell8_meet : iter 23 321400594 = iter 23 2892605345 := by
  decide +kernel
/-- Cell 9 at j = 1089: u = 675 + 1089*1024 = 1115811, B = 642707218, arrivals 131/112. -/
theorem cell9_arrivals :
    iter 131 642707218 = 1 ∧ iter 112 5784364961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642707218 ↔ P 5784364961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 642707218 ≠ iter k 5784364961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1089: u = 163 + 1089*2048 = 2230435, B = 1284730642, arrivals 143/208. -/
theorem cell10_arrivals :
    iter 143 1284730642 = 1 ∧ iter 208 11562575777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1284730642 ↔ P 11562575777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1284730642 ≠ iter k 11562575777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1089: u = 1187 + 1089*4096 = 4461731, B = 2569957138, arrivals 117/117. -/
theorem cell11_arrivals :
    iter 117 2569957138 = 1 ∧ iter 117 23129614241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2569957138 ↔ P 23129614241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 65, value 129080. -/
theorem cell11_meet : iter 65 2569957138 = iter 65 23129614241 := by
  decide +kernel
/-- Cell 12 at j = 1089: u = 7331 + 1089*8192 = 8928419, B = 5142769426, arrivals 88/137. -/
theorem cell12_arrivals :
    iter 88 5142769426 = 1 ∧ iter 137 46284924833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5142769426 ↔ P 46284924833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5142769426 ≠ iter k 46284924833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1089: u = 3235 + 1089*16384 = 17845411, B = 10278956818, arrivals 119/173. -/
theorem cell13_arrivals :
    iter 119 10278956818 = 1 ∧ iter 173 92510611361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10278956818 ↔ P 92510611361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 10278956818 = iter 172 92510611361 := by
  decide +kernel
/-- Cell 14 at j = 1089: u = 11427 + 1089*32768 = 35695779, B = 20560768786, arrivals 74/174. -/
theorem cell14_arrivals :
    iter 74 20560768786 = 1 ∧ iter 174 185046919073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20560768786 ↔ P 185046919073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 20560768786 = iter 173 185046919073 := by
  decide +kernel
/-- Cell 16 at j = 1089: u = 27811 + 1089*131072 = 142765219, B = 82232766226, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 82232766226 = 1 ∧ iter 138 740094896033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82232766226 ↔ P 740094896033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 25755806. -/
theorem cell16_meet : iter 37 82232766226 = iter 37 740094896033 := by
  decide +kernel
/-- Cell 17 at j = 1089: u = 224419 + 1089*262144 = 285699235, B = 164562759442, arrivals 215/123. -/
theorem cell17_arrivals :
    iter 215 164562759442 = 1 ∧ iter 123 1481064834977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164562759442 ↔ P 1481064834977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 164562759442 = iter 214 1481064834977 := by
  decide +kernel
/-- Cell 18 at j = 1089: u = 93347 + 1089*524288 = 571042979, B = 328920755986, arrivals 189/140. -/
theorem cell18_arrivals :
    iter 189 328920755986 = 1 ∧ iter 140 2960286803873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328920755986 ↔ P 2960286803873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 328920755986 ≠ iter k 2960286803873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1089: u = 409824419 + 1089*452984832 = 493710306467, B = 284377136525074, arrivals 137/137. -/
theorem cell28_arrivals :
    iter 137 284377136525074 = 1 ∧ iter 137 2559394228725665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284377136525074 ↔ P 2559394228725665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 104, value 13808. -/
theorem cell28_meet : iter 104 284377136525074 = iter 104 2559394228725665 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1089: [0, 3, 9, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1254610 ≠ iter k 11291489 ∧
    iter k 10042642 ≠ iter k 90383777 ∧
    iter k 642707218 ≠ iter k 5784364961 ∧
    iter k 1284730642 ≠ iter k 11562575777 ∧
    iter k 5142769426 ≠ iter k 46284924833 ∧
    iter k 328920755986 ≠ iter k 2960286803873 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1089

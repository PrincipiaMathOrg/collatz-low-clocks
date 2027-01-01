set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2315.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2315, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2315 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2315.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2315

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










/-- Cell 0 at j = 2315: u = 0 + 2315*2 = 4630, B = 2666962, arrivals 123/115. -/
theorem cell0_arrivals :
    iter 123 2666962 = 1 ∧ iter 115 24002657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2666962 ↔ P 24002657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 2666962 = iter 122 24002657 := by
  decide +kernel
/-- Cell 1 at j = 2315: u = 1 + 2315*4 = 9261, B = 5334418, arrivals 67/170. -/
theorem cell1_arrivals :
    iter 67 5334418 = 1 ∧ iter 170 48009761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5334418 ↔ P 48009761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5334418 ≠ iter k 48009761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2315: u = 7 + 2315*8 = 18527, B = 10671634, arrivals 82/82. -/
theorem cell2_arrivals :
    iter 82 10671634 = 1 ∧ iter 82 96044705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10671634 ↔ P 96044705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 285221. -/
theorem cell2_meet : iter 29 10671634 = iter 29 96044705 := by
  decide +kernel
/-- Cell 3 at j = 2315: u = 11 + 2315*16 = 37051, B = 21341458, arrivals 99/137. -/
theorem cell3_arrivals :
    iter 99 21341458 = 1 ∧ iter 137 192073121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21341458 ↔ P 192073121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 136, value 2. -/
theorem cell3_meet : iter 136 21341458 = iter 136 192073121 := by
  decide +kernel
/-- Cell 4 at j = 2315: u = 19 + 2315*32 = 74099, B = 42681106, arrivals 211/146. -/
theorem cell4_arrivals :
    iter 211 42681106 = 1 ∧ iter 146 384129953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42681106 ↔ P 384129953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42681106 ≠ iter k 384129953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2315: u = 3 + 2315*64 = 148163, B = 85341970, arrivals 101/120. -/
theorem cell5_arrivals :
    iter 101 85341970 = 1 ∧ iter 120 768077729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85341970 ↔ P 768077729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85341970 ≠ iter k 768077729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2315: u = 99 + 2315*128 = 296419, B = 170737426, arrivals 186/110. -/
theorem cell6_arrivals :
    iter 186 170737426 = 1 ∧ iter 110 1536636833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170737426 ↔ P 1536636833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 185, value 2. -/
theorem cell6_meet : iter 185 170737426 = iter 185 1536636833 := by
  decide +kernel
/-- Cell 7 at j = 2315: u = 35 + 2315*256 = 592675, B = 341380882, arrivals 203/176. -/
theorem cell7_arrivals :
    iter 203 341380882 = 1 ∧ iter 176 3072427937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341380882 ↔ P 3072427937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 341380882 ≠ iter k 3072427937 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2315: u = 419 + 2315*512 = 1185699, B = 682962706, arrivals 74/139. -/
theorem cell8_arrivals :
    iter 74 682962706 = 1 ∧ iter 139 6146664353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682962706 ↔ P 6146664353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 682962706 ≠ iter k 6146664353 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2315: u = 675 + 2315*1024 = 2371235, B = 1365831442, arrivals 151/105. -/
theorem cell9_arrivals :
    iter 151 1365831442 = 1 ∧ iter 105 12292482977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1365831442 ↔ P 12292482977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 1365831442 = iter 150 12292482977 := by
  decide +kernel
/-- Cell 10 at j = 2315: u = 163 + 2315*2048 = 4741283, B = 2730979090, arrivals 179/179. -/
theorem cell10_arrivals :
    iter 179 2730979090 = 1 ∧ iter 179 24578811809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2730979090 ↔ P 24578811809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 70, value 347204. -/
theorem cell10_meet : iter 70 2730979090 = iter 70 24578811809 := by
  decide +kernel
/-- Cell 11 at j = 2315: u = 1187 + 2315*4096 = 9483427, B = 5462454034, arrivals 180/264. -/
theorem cell11_arrivals :
    iter 180 5462454034 = 1 ∧ iter 264 49162086305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5462454034 ↔ P 49162086305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 263, value 2. -/
theorem cell11_meet : iter 263 5462454034 = iter 263 49162086305 := by
  decide +kernel
/-- Cell 12 at j = 2315: u = 7331 + 2315*8192 = 18971811, B = 10927763218, arrivals 146/154. -/
theorem cell12_arrivals :
    iter 146 10927763218 = 1 ∧ iter 154 98349868961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10927763218 ↔ P 98349868961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 10927763218 = iter 153 98349868961 := by
  decide +kernel
/-- Cell 13 at j = 2315: u = 3235 + 2315*16384 = 37932195, B = 21848944402, arrivals 182/163. -/
theorem cell13_arrivals :
    iter 182 21848944402 = 1 ∧ iter 163 196640499617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21848944402 ↔ P 196640499617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21848944402 ≠ iter k 196640499617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2315: u = 11427 + 2315*32768 = 75869347, B = 43700743954, arrivals 99/145. -/
theorem cell14_arrivals :
    iter 99 43700743954 = 1 ∧ iter 145 393306695585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43700743954 ↔ P 393306695585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 144, value 2. -/
theorem cell14_meet : iter 144 43700743954 = iter 144 393306695585 := by
  decide +kernel
/-- Cell 16 at j = 2315: u = 27811 + 2315*131072 = 303459491, B = 174792666898, arrivals 185/101. -/
theorem cell16_arrivals :
    iter 185 174792666898 = 1 ∧ iter 101 1573134002081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174792666898 ↔ P 1573134002081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 184, value 2. -/
theorem cell16_meet : iter 184 174792666898 = iter 184 1573134002081 := by
  decide +kernel
/-- Cell 17 at j = 2315: u = 224419 + 2315*262144 = 607087779, B = 349682560786, arrivals 159/151. -/
theorem cell17_arrivals :
    iter 159 349682560786 = 1 ∧ iter 151 3147143047073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349682560786 ↔ P 3147143047073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 349682560786 = iter 158 3147143047073 := by
  decide +kernel
/-- Cell 18 at j = 2315: u = 93347 + 2315*524288 = 1213820067, B = 699160358674, arrivals 198/149. -/
theorem cell18_arrivals :
    iter 198 699160358674 = 1 ∧ iter 149 6292443228065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699160358674 ↔ P 6292443228065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 699160358674 ≠ iter k 6292443228065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2315: u = 409824419 + 2315*452984832 = 1049069710499, B = 604264153247506, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 604264153247506 = 1 ∧ iter 230 5438377379227553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604264153247506 ↔ P 5438377379227553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 61, value 17985125918. -/
theorem cell28_meet : iter 61 604264153247506 = iter 61 5438377379227553 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2315: [1, 4, 5, 7, 8, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5334418 ≠ iter k 48009761 ∧
    iter k 42681106 ≠ iter k 384129953 ∧
    iter k 85341970 ≠ iter k 768077729 ∧
    iter k 341380882 ≠ iter k 3072427937 ∧
    iter k 682962706 ≠ iter k 6146664353 ∧
    iter k 21848944402 ≠ iter k 196640499617 ∧
    iter k 699160358674 ≠ iter k 6292443228065 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2315

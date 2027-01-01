set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2917.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2917, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2917 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2917.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2917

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










/-- Cell 0 at j = 2917: u = 0 + 2917*2 = 5834, B = 3360466, arrivals 44/106. -/
theorem cell0_arrivals :
    iter 44 3360466 = 1 ∧ iter 106 30244193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3360466 ↔ P 30244193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 3360466 = iter 105 30244193 := by
  decide +kernel
/-- Cell 1 at j = 2917: u = 1 + 2917*4 = 11669, B = 6721426, arrivals 80/99. -/
theorem cell1_arrivals :
    iter 80 6721426 = 1 ∧ iter 99 60492833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6721426 ↔ P 60492833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6721426 ≠ iter k 60492833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2917: u = 7 + 2917*8 = 23343, B = 13445650, arrivals 108/165. -/
theorem cell2_arrivals :
    iter 108 13445650 = 1 ∧ iter 165 121010849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13445650 ↔ P 121010849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13445650 ≠ iter k 121010849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2917: u = 11 + 2917*16 = 46683, B = 26889490, arrivals 120/120. -/
theorem cell3_arrivals :
    iter 120 26889490 = 1 ∧ iter 120 242005409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26889490 ↔ P 242005409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 19, value 3028484. -/
theorem cell3_meet : iter 19 26889490 = iter 19 242005409 := by
  decide +kernel
/-- Cell 4 at j = 2917: u = 19 + 2917*32 = 93363, B = 53777170, arrivals 102/167. -/
theorem cell4_arrivals :
    iter 102 53777170 = 1 ∧ iter 167 483994529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53777170 ↔ P 483994529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53777170 ≠ iter k 483994529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2917: u = 3 + 2917*64 = 186691, B = 107534098, arrivals 141/103. -/
theorem cell5_arrivals :
    iter 141 107534098 = 1 ∧ iter 103 967806881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107534098 ↔ P 967806881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 107534098 = iter 140 967806881 := by
  decide +kernel
/-- Cell 6 at j = 2917: u = 99 + 2917*128 = 373475, B = 215121682, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 215121682 = 1 ∧ iter 115 1936095137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215121682 ↔ P 1936095137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 30664217. -/
theorem cell6_meet : iter 25 215121682 = iter 25 1936095137 := by
  decide +kernel
/-- Cell 7 at j = 2917: u = 35 + 2917*256 = 746787, B = 430149394, arrivals 189/105. -/
theorem cell7_arrivals :
    iter 189 430149394 = 1 ∧ iter 105 3871344545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430149394 ↔ P 3871344545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 188, value 2. -/
theorem cell7_meet : iter 188 430149394 = iter 188 3871344545 := by
  decide +kernel
/-- Cell 8 at j = 2917: u = 419 + 2917*512 = 1493923, B = 860499730, arrivals 190/190. -/
theorem cell8_arrivals :
    iter 190 860499730 = 1 ∧ iter 190 7744497569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860499730 ↔ P 7744497569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 76, value 46154. -/
theorem cell8_meet : iter 76 860499730 = iter 76 7744497569 := by
  decide +kernel
/-- Cell 9 at j = 2917: u = 675 + 2917*1024 = 2987683, B = 1720905490, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 1720905490 = 1 ∧ iter 118 15488149409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1720905490 ↔ P 15488149409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 61326011. -/
theorem cell9_meet : iter 27 1720905490 = iter 27 15488149409 := by
  decide +kernel
/-- Cell 10 at j = 2917: u = 163 + 2917*2048 = 5974179, B = 3441127186, arrivals 173/192. -/
theorem cell10_arrivals :
    iter 173 3441127186 = 1 ∧ iter 192 30970144673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3441127186 ↔ P 30970144673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3441127186 ≠ iter k 30970144673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2917: u = 1187 + 2917*4096 = 11949219, B = 6882750226, arrivals 193/193. -/
theorem cell11_arrivals :
    iter 193 6882750226 = 1 ∧ iter 193 61944752033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6882750226 ↔ P 61944752033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 6467159. -/
theorem cell11_meet : iter 37 6882750226 = iter 37 61944752033 := by
  decide +kernel
/-- Cell 12 at j = 2917: u = 7331 + 2917*8192 = 23903395, B = 13768355602, arrivals 118/194. -/
theorem cell12_arrivals :
    iter 118 13768355602 = 1 ∧ iter 194 123915200417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13768355602 ↔ P 123915200417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 13768355602 = iter 193 123915200417 := by
  decide +kernel
/-- Cell 13 at j = 2917: u = 3235 + 2917*16384 = 47795363, B = 27530129170, arrivals 176/157. -/
theorem cell13_arrivals :
    iter 176 27530129170 = 1 ∧ iter 157 247771162529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27530129170 ↔ P 247771162529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27530129170 ≠ iter k 247771162529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2917: u = 11427 + 2917*32768 = 95595683, B = 55063113490, arrivals 150/150. -/
theorem cell14_arrivals :
    iter 150 55063113490 = 1 ∧ iter 150 495568021409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55063113490 ↔ P 495568021409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 1241719490. -/
theorem cell14_meet : iter 34 55063113490 = iter 34 495568021409 := by
  decide +kernel
/-- Cell 16 at j = 2917: u = 27811 + 2917*131072 = 382364835, B = 220242145042, arrivals 160/179. -/
theorem cell16_arrivals :
    iter 160 220242145042 = 1 ∧ iter 179 1982179305377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220242145042 ↔ P 1982179305377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 220242145042 ≠ iter k 1982179305377 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2917: u = 224419 + 2917*262144 = 764898467, B = 440581517074, arrivals 180/199. -/
theorem cell17_arrivals :
    iter 180 440581517074 = 1 ∧ iter 199 3965233653665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440581517074 ↔ P 3965233653665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 440581517074 ≠ iter k 3965233653665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2917: u = 93347 + 2917*524288 = 1529441443, B = 880958271250, arrivals 219/192. -/
theorem cell18_arrivals :
    iter 219 880958271250 = 1 ∧ iter 192 7928624441249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880958271250 ↔ P 7928624441249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 880958271250 ≠ iter k 7928624441249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2917: u = 409824419 + 2917*452984832 = 1321766579363, B = 761337549713170, arrivals 354/167. -/
theorem cell28_arrivals :
    iter 354 761337549713170 = 1 ∧ iter 167 6852037947418529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761337549713170 ↔ P 6852037947418529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 761337549713170 ≠ iter k 6852037947418529 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2917: [1, 2, 4, 10, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6721426 ≠ iter k 60492833 ∧
    iter k 13445650 ≠ iter k 121010849 ∧
    iter k 53777170 ≠ iter k 483994529 ∧
    iter k 3441127186 ≠ iter k 30970144673 ∧
    iter k 27530129170 ≠ iter k 247771162529 ∧
    iter k 220242145042 ≠ iter k 1982179305377 ∧
    iter k 440581517074 ≠ iter k 3965233653665 ∧
    iter k 880958271250 ≠ iter k 7928624441249 ∧
    iter k 761337549713170 ≠ iter k 6852037947418529 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2917

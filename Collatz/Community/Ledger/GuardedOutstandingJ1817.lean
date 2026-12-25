set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1817.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1817, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1817 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1817.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1817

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










/-- Cell 0 at j = 1817: u = 0 + 1817*2 = 3634, B = 2093266, arrivals 91/118. -/
theorem cell0_arrivals :
    iter 91 2093266 = 1 ∧ iter 118 18839393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2093266 ↔ P 18839393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2093266 ≠ iter k 18839393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1817: u = 1 + 1817*4 = 7269, B = 4187026, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 4187026 = 1 ∧ iter 92 37683233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4187026 ↔ P 37683233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 17705. -/
theorem cell1_meet : iter 38 4187026 = iter 38 37683233 := by
  decide +kernel
/-- Cell 2 at j = 1817: u = 7 + 1817*8 = 14543, B = 8376850, arrivals 93/120. -/
theorem cell2_arrivals :
    iter 93 8376850 = 1 ∧ iter 120 75391649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8376850 ↔ P 75391649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8376850 ≠ iter k 75391649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1817: u = 11 + 1817*16 = 29083, B = 16751890, arrivals 105/105. -/
theorem cell3_arrivals :
    iter 105 16751890 = 1 ∧ iter 105 150767009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16751890 ↔ P 150767009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 1343180. -/
theorem cell3_meet : iter 29 16751890 = iter 29 150767009 := by
  decide +kernel
/-- Cell 4 at j = 1817: u = 19 + 1817*32 = 58163, B = 33501970, arrivals 95/160. -/
theorem cell4_arrivals :
    iter 95 33501970 = 1 ∧ iter 160 301517729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33501970 ↔ P 301517729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33501970 ≠ iter k 301517729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1817: u = 3 + 1817*64 = 116291, B = 66983698, arrivals 153/77. -/
theorem cell5_arrivals :
    iter 153 66983698 = 1 ∧ iter 77 602853281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66983698 ↔ P 602853281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 66983698 = iter 152 602853281 := by
  decide +kernel
/-- Cell 6 at j = 1817: u = 99 + 1817*128 = 232675, B = 134020882, arrivals 173/108. -/
theorem cell6_arrivals :
    iter 173 134020882 = 1 ∧ iter 108 1206187937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134020882 ↔ P 1206187937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 134020882 ≠ iter k 1206187937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1817: u = 35 + 1817*256 = 465187, B = 267947794, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 267947794 = 1 ∧ iter 98 2411530145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267947794 ↔ P 2411530145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 40237553. -/
theorem cell7_meet : iter 17 267947794 = iter 17 2411530145 := by
  decide +kernel
/-- Cell 8 at j = 1817: u = 419 + 1817*512 = 930723, B = 536096530, arrivals 80/126. -/
theorem cell8_arrivals :
    iter 80 536096530 = 1 ∧ iter 126 4824868769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536096530 ↔ P 4824868769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 125, value 2. -/
theorem cell8_meet : iter 125 536096530 = iter 125 4824868769 := by
  decide +kernel
/-- Cell 9 at j = 1817: u = 675 + 1817*1024 = 1861283, B = 1072099090, arrivals 100/100. -/
theorem cell9_arrivals :
    iter 100 1072099090 = 1 ∧ iter 100 9648891809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072099090 ↔ P 9648891809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 78, value 533. -/
theorem cell9_meet : iter 78 1072099090 = iter 78 9648891809 := by
  decide +kernel
/-- Cell 10 at j = 1817: u = 163 + 1817*2048 = 3721379, B = 2143514386, arrivals 101/104. -/
theorem cell10_arrivals :
    iter 101 2143514386 = 1 ∧ iter 104 19291629473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2143514386 ↔ P 19291629473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2143514386 ≠ iter k 19291629473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1817: u = 1187 + 1817*4096 = 7443619, B = 4287524626, arrivals 186/167. -/
theorem cell11_arrivals :
    iter 186 4287524626 = 1 ∧ iter 167 38587721633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4287524626 ↔ P 38587721633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4287524626 ≠ iter k 38587721633 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1817: u = 7331 + 1817*8192 = 14892195, B = 8577904402, arrivals 106/141. -/
theorem cell12_arrivals :
    iter 106 8577904402 = 1 ∧ iter 141 77201139617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8577904402 ↔ P 77201139617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8577904402 ≠ iter k 77201139617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1817: u = 3235 + 1817*16384 = 29772963, B = 17149226770, arrivals 188/161. -/
theorem cell13_arrivals :
    iter 188 17149226770 = 1 ∧ iter 161 154343040929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17149226770 ↔ P 154343040929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17149226770 ≠ iter k 154343040929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1817: u = 11427 + 1817*32768 = 59550883, B = 34301308690, arrivals 143/189. -/
theorem cell14_arrivals :
    iter 143 34301308690 = 1 ∧ iter 189 308711778209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34301308690 ↔ P 308711778209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 34301308690 = iter 188 308711778209 := by
  decide +kernel
/-- Cell 16 at j = 1817: u = 27811 + 1817*131072 = 238185635, B = 137194925842, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 137194925842 = 1 ∧ iter 145 1234754332577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137194925842 ↔ P 1234754332577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 128910872. -/
theorem cell16_meet : iter 37 137194925842 = iter 37 1234754332577 := by
  decide +kernel
/-- Cell 17 at j = 1817: u = 224419 + 1817*262144 = 476540067, B = 274487078674, arrivals 111/295. -/
theorem cell17_arrivals :
    iter 111 274487078674 = 1 ∧ iter 295 2470383708065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274487078674 ↔ P 2470383708065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 294, value 2. -/
theorem cell17_meet : iter 294 274487078674 = iter 294 2470383708065 := by
  decide +kernel
/-- Cell 18 at j = 1817: u = 93347 + 1817*524288 = 952724643, B = 548769394450, arrivals 109/250. -/
theorem cell18_arrivals :
    iter 109 548769394450 = 1 ∧ iter 250 4938924550049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548769394450 ↔ P 4938924550049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 548769394450 ≠ iter k 4938924550049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1817: u = 409824419 + 1817*452984832 = 823483264163, B = 474326360157970, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 474326360157970 = 1 ∧ iter 179 4268937241421729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474326360157970 ↔ P 4268937241421729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 99041278439. -/
theorem cell28_meet : iter 36 474326360157970 = iter 36 4268937241421729 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1817: [0, 2, 4, 6, 10, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2093266 ≠ iter k 18839393 ∧
    iter k 8376850 ≠ iter k 75391649 ∧
    iter k 33501970 ≠ iter k 301517729 ∧
    iter k 134020882 ≠ iter k 1206187937 ∧
    iter k 2143514386 ≠ iter k 19291629473 ∧
    iter k 4287524626 ≠ iter k 38587721633 ∧
    iter k 8577904402 ≠ iter k 77201139617 ∧
    iter k 17149226770 ≠ iter k 154343040929 ∧
    iter k 548769394450 ≠ iter k 4938924550049 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1817

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1797.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1797, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1797 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1797.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1797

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










/-- Cell 0 at j = 1797: u = 0 + 1797*2 = 3594, B = 2070226, arrivals 129/148. -/
theorem cell0_arrivals :
    iter 129 2070226 = 1 ∧ iter 148 18632033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2070226 ↔ P 18632033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2070226 ≠ iter k 18632033 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1797: u = 1 + 1797*4 = 7189, B = 4140946, arrivals 130/252. -/
theorem cell1_arrivals :
    iter 130 4140946 = 1 ∧ iter 252 37268513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4140946 ↔ P 37268513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 251, value 2. -/
theorem cell1_meet : iter 251 4140946 = iter 251 37268513 := by
  decide +kernel
/-- Cell 2 at j = 1797: u = 7 + 1797*8 = 14383, B = 8284690, arrivals 123/123. -/
theorem cell2_arrivals :
    iter 123 8284690 = 1 ∧ iter 123 74562209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8284690 ↔ P 74562209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 65, value 3746. -/
theorem cell2_meet : iter 65 8284690 = iter 65 74562209 := by
  decide +kernel
/-- Cell 3 at j = 1797: u = 11 + 1797*16 = 28763, B = 16567570, arrivals 216/216. -/
theorem cell3_arrivals :
    iter 216 16567570 = 1 ∧ iter 216 149108129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16567570 ↔ P 149108129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 2361602. -/
theorem cell3_meet : iter 25 16567570 = iter 25 149108129 := by
  decide +kernel
/-- Cell 4 at j = 1797: u = 19 + 1797*32 = 57523, B = 33133330, arrivals 95/198. -/
theorem cell4_arrivals :
    iter 95 33133330 = 1 ∧ iter 198 298199969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33133330 ↔ P 298199969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33133330 ≠ iter k 298199969 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1797: u = 3 + 1797*64 = 115011, B = 66246418, arrivals 115/115. -/
theorem cell5_arrivals :
    iter 115 66246418 = 1 ∧ iter 115 596217761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66246418 ↔ P 596217761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 55, value 10221491. -/
theorem cell5_meet : iter 55 66246418 = iter 55 596217761 := by
  decide +kernel
/-- Cell 6 at j = 1797: u = 99 + 1797*128 = 230115, B = 132546322, arrivals 200/173. -/
theorem cell6_arrivals :
    iter 200 132546322 = 1 ∧ iter 173 1192916897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132546322 ↔ P 1192916897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 132546322 ≠ iter k 1192916897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1797: u = 35 + 1797*256 = 460067, B = 264998674, arrivals 182/220. -/
theorem cell7_arrivals :
    iter 182 264998674 = 1 ∧ iter 220 2384988065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264998674 ↔ P 2384988065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 219, value 2. -/
theorem cell7_meet : iter 219 264998674 = iter 219 2384988065 := by
  decide +kernel
/-- Cell 8 at j = 1797: u = 419 + 1797*512 = 920483, B = 530198290, arrivals 129/129. -/
theorem cell8_arrivals :
    iter 129 530198290 = 1 ∧ iter 129 4771784609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530198290 ↔ P 4771784609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 6298031. -/
theorem cell8_meet : iter 27 530198290 = iter 27 4771784609 := by
  decide +kernel
/-- Cell 9 at j = 1797: u = 675 + 1797*1024 = 1840803, B = 1060302610, arrivals 119/149. -/
theorem cell9_arrivals :
    iter 119 1060302610 = 1 ∧ iter 149 9542723489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060302610 ↔ P 9542723489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 1060302610 = iter 148 9542723489 := by
  decide +kernel
/-- Cell 10 at j = 1797: u = 163 + 1797*2048 = 3680419, B = 2119921426, arrivals 120/223. -/
theorem cell10_arrivals :
    iter 120 2119921426 = 1 ∧ iter 223 19079292833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2119921426 ↔ P 19079292833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2119921426 ≠ iter k 19079292833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1797: u = 1187 + 1797*4096 = 7361699, B = 4240338706, arrivals 102/148. -/
theorem cell11_arrivals :
    iter 102 4240338706 = 1 ∧ iter 148 38163048353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4240338706 ↔ P 38163048353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 147, value 2. -/
theorem cell11_meet : iter 147 4240338706 = iter 147 38163048353 := by
  decide +kernel
/-- Cell 12 at j = 1797: u = 7331 + 1797*8192 = 14728355, B = 8483532562, arrivals 149/233. -/
theorem cell12_arrivals :
    iter 149 8483532562 = 1 ∧ iter 233 76351793057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8483532562 ↔ P 76351793057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 232, value 2. -/
theorem cell12_meet : iter 232 8483532562 = iter 232 76351793057 := by
  decide +kernel
/-- Cell 13 at j = 1797: u = 3235 + 1797*16384 = 29445283, B = 16960483090, arrivals 142/123. -/
theorem cell13_arrivals :
    iter 142 16960483090 = 1 ∧ iter 123 152644347809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16960483090 ↔ P 152644347809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16960483090 ≠ iter k 152644347809 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1797: u = 11427 + 1797*32768 = 58895523, B = 33923821330, arrivals 265/89. -/
theorem cell14_arrivals :
    iter 265 33923821330 = 1 ∧ iter 89 305314391969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33923821330 ↔ P 305314391969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 264, value 2. -/
theorem cell14_meet : iter 264 33923821330 = iter 264 305314391969 := by
  decide +kernel
/-- Cell 16 at j = 1797: u = 27811 + 1797*131072 = 235564195, B = 135684976402, arrivals 153/126. -/
theorem cell16_arrivals :
    iter 153 135684976402 = 1 ∧ iter 126 1221164787617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135684976402 ↔ P 1221164787617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 135684976402 ≠ iter k 1221164787617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1797: u = 224419 + 1797*262144 = 471297187, B = 271467179794, arrivals 211/211. -/
theorem cell17_arrivals :
    iter 211 271467179794 = 1 ∧ iter 211 2443204618145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271467179794 ↔ P 2443204618145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 106, value 21620. -/
theorem cell17_meet : iter 106 271467179794 = iter 106 2443204618145 := by
  decide +kernel
/-- Cell 18 at j = 1797: u = 93347 + 1797*524288 = 942238883, B = 542729596690, arrivals 128/269. -/
theorem cell18_arrivals :
    iter 128 542729596690 = 1 ∧ iter 269 4884566370209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542729596690 ↔ P 4884566370209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 542729596690 ≠ iter k 4884566370209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1797: u = 409824419 + 1797*452984832 = 814423567523, B = 469107974893330, arrivals 212/217. -/
theorem cell28_arrivals :
    iter 212 469107974893330 = 1 ∧ iter 217 4221971774039969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469107974893330 ↔ P 4221971774039969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 469107974893330 ≠ iter k 4221971774039969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1797: [0, 4, 6, 10, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2070226 ≠ iter k 18632033 ∧
    iter k 33133330 ≠ iter k 298199969 ∧
    iter k 132546322 ≠ iter k 1192916897 ∧
    iter k 2119921426 ≠ iter k 19079292833 ∧
    iter k 16960483090 ≠ iter k 152644347809 ∧
    iter k 135684976402 ≠ iter k 1221164787617 ∧
    iter k 542729596690 ≠ iter k 4884566370209 ∧
    iter k 469107974893330 ≠ iter k 4221971774039969 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1797

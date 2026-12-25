set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2422.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2422, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2422 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2422.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2422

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










/-- Cell 0 at j = 2422: u = 0 + 2422*2 = 4844, B = 2790226, arrivals 112/131. -/
theorem cell0_arrivals :
    iter 112 2790226 = 1 ∧ iter 131 25112033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2790226 ↔ P 25112033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2790226 ≠ iter k 25112033 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2422: u = 1 + 2422*4 = 9689, B = 5580946, arrivals 113/151. -/
theorem cell1_arrivals :
    iter 113 5580946 = 1 ∧ iter 151 50228513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5580946 ↔ P 50228513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 150, value 2. -/
theorem cell1_meet : iter 150 5580946 = iter 150 50228513 := by
  decide +kernel
/-- Cell 2 at j = 2422: u = 7 + 2422*8 = 19383, B = 11164690, arrivals 106/125. -/
theorem cell2_arrivals :
    iter 106 11164690 = 1 ∧ iter 125 100482209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11164690 ↔ P 100482209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11164690 ≠ iter k 100482209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2422: u = 11 + 2422*16 = 38763, B = 22327570, arrivals 107/207. -/
theorem cell3_arrivals :
    iter 107 22327570 = 1 ∧ iter 207 200948129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22327570 ↔ P 200948129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 206, value 2. -/
theorem cell3_meet : iter 206 22327570 = iter 206 200948129 := by
  decide +kernel
/-- Cell 4 at j = 2422: u = 19 + 2422*32 = 77523, B = 44653330, arrivals 108/97. -/
theorem cell4_arrivals :
    iter 108 44653330 = 1 ∧ iter 97 401879969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44653330 ↔ P 401879969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44653330 ≠ iter k 401879969 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2422: u = 3 + 2422*64 = 155011, B = 89286418, arrivals 109/98. -/
theorem cell5_arrivals :
    iter 109 89286418 = 1 ∧ iter 98 803577761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89286418 ↔ P 803577761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 89286418 ≠ iter k 803577761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2422: u = 99 + 2422*128 = 310115, B = 178626322, arrivals 80/80. -/
theorem cell6_arrivals :
    iter 80 178626322 = 1 ∧ iter 80 1607636897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178626322 ↔ P 1607636897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 1790300. -/
theorem cell6_meet : iter 32 178626322 = iter 32 1607636897 := by
  decide +kernel
/-- Cell 7 at j = 2422: u = 35 + 2422*256 = 620067, B = 357158674, arrivals 100/81. -/
theorem cell7_arrivals :
    iter 100 357158674 = 1 ∧ iter 81 3214428065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357158674 ↔ P 3214428065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 357158674 ≠ iter k 3214428065 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2422: u = 419 + 2422*512 = 1240483, B = 714518290, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 714518290 = 1 ∧ iter 158 6430664609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714518290 ↔ P 6430664609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 849710. -/
theorem cell8_meet : iter 43 714518290 = iter 43 6430664609 := by
  decide +kernel
/-- Cell 9 at j = 2422: u = 675 + 2422*1024 = 2480803, B = 1428942610, arrivals 129/186. -/
theorem cell9_arrivals :
    iter 129 1428942610 = 1 ∧ iter 186 12860483489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1428942610 ↔ P 12860483489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1428942610 ≠ iter k 12860483489 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2422: u = 163 + 2422*2048 = 4960419, B = 2857201426, arrivals 179/187. -/
theorem cell10_arrivals :
    iter 179 2857201426 = 1 ∧ iter 187 25714812833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2857201426 ↔ P 25714812833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 2857201426 = iter 186 25714812833 := by
  decide +kernel
/-- Cell 11 at j = 2422: u = 1187 + 2422*4096 = 9921699, B = 5714898706, arrivals 169/180. -/
theorem cell11_arrivals :
    iter 169 5714898706 = 1 ∧ iter 180 51434088353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5714898706 ↔ P 51434088353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5714898706 ≠ iter k 51434088353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2422: u = 7331 + 2422*8192 = 19848355, B = 11432652562, arrivals 143/170. -/
theorem cell12_arrivals :
    iter 143 11432652562 = 1 ∧ iter 170 102893873057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11432652562 ↔ P 102893873057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11432652562 ≠ iter k 102893873057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2422: u = 3235 + 2422*16384 = 39685283, B = 22858723090, arrivals 87/144. -/
theorem cell13_arrivals :
    iter 87 22858723090 = 1 ∧ iter 144 205728507809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22858723090 ↔ P 205728507809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22858723090 ≠ iter k 205728507809 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2422: u = 11427 + 2422*32768 = 79375523, B = 45720301330, arrivals 107/156. -/
theorem cell14_arrivals :
    iter 107 45720301330 = 1 ∧ iter 156 411482711969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45720301330 ↔ P 411482711969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45720301330 ≠ iter k 411482711969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2422: u = 27811 + 2422*131072 = 317484195, B = 182870896402, arrivals 185/174. -/
theorem cell16_arrivals :
    iter 185 182870896402 = 1 ∧ iter 174 1645838067617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182870896402 ↔ P 1645838067617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 182870896402 ≠ iter k 1645838067617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2422: u = 224419 + 2422*262144 = 635137187, B = 365839019794, arrivals 121/148. -/
theorem cell17_arrivals :
    iter 121 365839019794 = 1 ∧ iter 148 3292551178145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365839019794 ↔ P 3292551178145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 365839019794 ≠ iter k 3292551178145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2422: u = 93347 + 2422*524288 = 1269918883, B = 731473276690, arrivals 195/195. -/
theorem cell18_arrivals :
    iter 195 731473276690 = 1 ∧ iter 195 6583259490209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731473276690 ↔ P 6583259490209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 22936061. -/
theorem cell18_meet : iter 53 731473276690 = iter 53 6583259490209 := by
  decide +kernel
/-- Cell 28 at j = 2422: u = 409824419 + 2422*452984832 = 1097539087523, B = 632182514413330, arrivals 360/181. -/
theorem cell28_arrivals :
    iter 360 632182514413330 = 1 ∧ iter 181 5689642629719969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632182514413330 ↔ P 5689642629719969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 632182514413330 ≠ iter k 5689642629719969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 2422: [0, 2, 4, 5, 7, 9, 11, 12, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2790226 ≠ iter k 25112033 ∧
    iter k 11164690 ≠ iter k 100482209 ∧
    iter k 44653330 ≠ iter k 401879969 ∧
    iter k 89286418 ≠ iter k 803577761 ∧
    iter k 357158674 ≠ iter k 3214428065 ∧
    iter k 1428942610 ≠ iter k 12860483489 ∧
    iter k 5714898706 ≠ iter k 51434088353 ∧
    iter k 11432652562 ≠ iter k 102893873057 ∧
    iter k 22858723090 ≠ iter k 205728507809 ∧
    iter k 45720301330 ≠ iter k 411482711969 ∧
    iter k 182870896402 ≠ iter k 1645838067617 ∧
    iter k 365839019794 ≠ iter k 3292551178145 ∧
    iter k 632182514413330 ≠ iter k 5689642629719969 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2422

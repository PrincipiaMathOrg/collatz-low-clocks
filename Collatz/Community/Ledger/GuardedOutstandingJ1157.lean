set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1157.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1157, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1157 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1157.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1157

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










/-- Cell 0 at j = 1157: u = 0 + 1157*2 = 2314, B = 1332946, arrivals 168/79. -/
theorem cell0_arrivals :
    iter 168 1332946 = 1 ∧ iter 79 11996513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1332946 ↔ P 11996513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1332946 ≠ iter k 11996513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1157: u = 1 + 1157*4 = 4629, B = 2666386, arrivals 115/169. -/
theorem cell1_arrivals :
    iter 115 2666386 = 1 ∧ iter 169 23997473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2666386 ↔ P 23997473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 2666386 = iter 168 23997473 := by
  decide +kernel
/-- Cell 2 at j = 1157: u = 7 + 1157*8 = 9263, B = 5335570, arrivals 67/135. -/
theorem cell2_arrivals :
    iter 67 5335570 = 1 ∧ iter 135 48020129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5335570 ↔ P 48020129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 5335570 = iter 134 48020129 := by
  decide +kernel
/-- Cell 3 at j = 1157: u = 11 + 1157*16 = 18523, B = 10669330, arrivals 171/82. -/
theorem cell3_arrivals :
    iter 171 10669330 = 1 ∧ iter 82 96023969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10669330 ↔ P 96023969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10669330 ≠ iter k 96023969 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1157: u = 19 + 1157*32 = 37043, B = 21336850, arrivals 172/88. -/
theorem cell4_arrivals :
    iter 172 21336850 = 1 ∧ iter 88 192031649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21336850 ↔ P 192031649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 21336850 = iter 171 192031649 := by
  decide +kernel
/-- Cell 5 at j = 1157: u = 3 + 1157*64 = 74051, B = 42653458, arrivals 84/154. -/
theorem cell5_arrivals :
    iter 84 42653458 = 1 ∧ iter 154 383881121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42653458 ↔ P 383881121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 42653458 = iter 153 383881121 := by
  decide +kernel
/-- Cell 6 at j = 1157: u = 99 + 1157*128 = 148195, B = 85360402, arrivals 90/155. -/
theorem cell6_arrivals :
    iter 90 85360402 = 1 ∧ iter 155 768243617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85360402 ↔ P 768243617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 85360402 ≠ iter k 768243617 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1157: u = 35 + 1157*256 = 296227, B = 170626834, arrivals 156/86. -/
theorem cell7_arrivals :
    iter 156 170626834 = 1 ∧ iter 86 1535641505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170626834 ↔ P 1535641505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 155, value 2. -/
theorem cell7_meet : iter 155 170626834 = iter 155 1535641505 := by
  decide +kernel
/-- Cell 8 at j = 1157: u = 419 + 1157*512 = 592803, B = 341454610, arrivals 87/149. -/
theorem cell8_arrivals :
    iter 87 341454610 = 1 ∧ iter 149 3073091489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341454610 ↔ P 3073091489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 148, value 2. -/
theorem cell8_meet : iter 148 341454610 = iter 148 3073091489 := by
  decide +kernel
/-- Cell 9 at j = 1157: u = 675 + 1157*1024 = 1185443, B = 682815250, arrivals 169/188. -/
theorem cell9_arrivals :
    iter 169 682815250 = 1 ∧ iter 188 6145337249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682815250 ↔ P 6145337249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 682815250 ≠ iter k 6145337249 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1157: u = 163 + 1157*2048 = 2369699, B = 1364946706, arrivals 178/216. -/
theorem cell10_arrivals :
    iter 178 1364946706 = 1 ∧ iter 216 12284520353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1364946706 ↔ P 12284520353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 1364946706 = iter 215 12284520353 := by
  decide +kernel
/-- Cell 11 at j = 1157: u = 1187 + 1157*4096 = 4740259, B = 2730389266, arrivals 90/179. -/
theorem cell11_arrivals :
    iter 90 2730389266 = 1 ∧ iter 179 24573503393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2730389266 ↔ P 24573503393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2730389266 ≠ iter k 24573503393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1157: u = 7331 + 1157*8192 = 9485475, B = 5463633682, arrivals 107/210. -/
theorem cell12_arrivals :
    iter 107 5463633682 = 1 ∧ iter 210 49172703137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5463633682 ↔ P 49172703137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5463633682 ≠ iter k 49172703137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1157: u = 3235 + 1157*16384 = 18959523, B = 10920685330, arrivals 162/181. -/
theorem cell13_arrivals :
    iter 162 10920685330 = 1 ∧ iter 181 98286167969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10920685330 ↔ P 98286167969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10920685330 ≠ iter k 98286167969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1157: u = 11427 + 1157*32768 = 37924003, B = 21844225810, arrivals 163/182. -/
theorem cell14_arrivals :
    iter 163 21844225810 = 1 ∧ iter 182 196598032289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21844225810 ↔ P 196598032289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21844225810 ≠ iter k 196598032289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1157: u = 27811 + 1157*131072 = 151678115, B = 87366594322, arrivals 130/165. -/
theorem cell16_arrivals :
    iter 130 87366594322 = 1 ∧ iter 165 786299348897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87366594322 ↔ P 786299348897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 87366594322 ≠ iter k 786299348897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1157: u = 224419 + 1157*262144 = 303525027, B = 174830415634, arrivals 101/196. -/
theorem cell17_arrivals :
    iter 101 174830415634 = 1 ∧ iter 196 1573473740705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174830415634 ↔ P 1573473740705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 174830415634 ≠ iter k 1573473740705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1157: u = 93347 + 1157*524288 = 606694563, B = 349456068370, arrivals 132/278. -/
theorem cell18_arrivals :
    iter 132 349456068370 = 1 ∧ iter 278 3145104615329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349456068370 ↔ P 3145104615329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 277, value 2. -/
theorem cell18_meet : iter 277 349456068370 = iter 277 3145104615329 := by
  decide +kernel
/-- Cell 28 at j = 1157: u = 409824419 + 1157*452984832 = 524513275043, B = 302119646424850, arrivals 156/153. -/
theorem cell28_arrivals :
    iter 156 302119646424850 = 1 ∧ iter 153 2719076817823649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302119646424850 ↔ P 2719076817823649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 302119646424850 ≠ iter k 2719076817823649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1157: [0, 3, 6, 9, 11, 12, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1332946 ≠ iter k 11996513 ∧
    iter k 10669330 ≠ iter k 96023969 ∧
    iter k 85360402 ≠ iter k 768243617 ∧
    iter k 682815250 ≠ iter k 6145337249 ∧
    iter k 2730389266 ≠ iter k 24573503393 ∧
    iter k 5463633682 ≠ iter k 49172703137 ∧
    iter k 10920685330 ≠ iter k 98286167969 ∧
    iter k 21844225810 ≠ iter k 196598032289 ∧
    iter k 87366594322 ≠ iter k 786299348897 ∧
    iter k 174830415634 ≠ iter k 1573473740705 ∧
    iter k 302119646424850 ≠ iter k 2719076817823649 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1157

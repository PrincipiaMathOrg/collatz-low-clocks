set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3382.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3382, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3382 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3382.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3382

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










/-- Cell 0 at j = 3382: u = 0 + 3382*2 = 6764, B = 3896146, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 3896146 = 1 ∧ iter 106 35065313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3896146 ↔ P 35065313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 889598. -/
theorem cell0_meet : iter 37 3896146 = iter 37 35065313 := by
  decide +kernel
/-- Cell 1 at j = 3382: u = 1 + 3382*4 = 13529, B = 7792786, arrivals 66/115. -/
theorem cell1_arrivals :
    iter 66 7792786 = 1 ∧ iter 115 70135073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7792786 ↔ P 70135073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7792786 ≠ iter k 70135073 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3382: u = 7 + 3382*8 = 27063, B = 15588370, arrivals 208/108. -/
theorem cell2_arrivals :
    iter 208 15588370 = 1 ∧ iter 108 140295329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15588370 ↔ P 140295329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 207, value 2. -/
theorem cell2_meet : iter 207 15588370 = iter 207 140295329 := by
  decide +kernel
/-- Cell 3 at j = 3382: u = 11 + 3382*16 = 54123, B = 31174930, arrivals 71/136. -/
theorem cell3_arrivals :
    iter 71 31174930 = 1 ∧ iter 136 280574369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31174930 ↔ P 280574369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31174930 ≠ iter k 280574369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3382: u = 19 + 3382*32 = 108243, B = 62348050, arrivals 107/118. -/
theorem cell4_arrivals :
    iter 107 62348050 = 1 ∧ iter 118 561132449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62348050 ↔ P 561132449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62348050 ≠ iter k 561132449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3382: u = 3 + 3382*64 = 216451, B = 124675858, arrivals 127/138. -/
theorem cell5_arrivals :
    iter 127 124675858 = 1 ∧ iter 138 1122082721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124675858 ↔ P 1122082721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 124675858 ≠ iter k 1122082721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3382: u = 99 + 3382*128 = 432995, B = 249405202, arrivals 212/212. -/
theorem cell6_arrivals :
    iter 212 249405202 = 1 ∧ iter 212 2244646817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249405202 ↔ P 2244646817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 9164. -/
theorem cell6_meet : iter 113 249405202 = iter 113 2244646817 := by
  decide +kernel
/-- Cell 7 at j = 3382: u = 35 + 3382*256 = 865827, B = 498716434, arrivals 113/75. -/
theorem cell7_arrivals :
    iter 113 498716434 = 1 ∧ iter 75 4488447905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498716434 ↔ P 4488447905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 112, value 2. -/
theorem cell7_meet : iter 112 498716434 = iter 112 4488447905 := by
  decide +kernel
/-- Cell 8 at j = 3382: u = 419 + 3382*512 = 1732003, B = 997633810, arrivals 111/125. -/
theorem cell8_arrivals :
    iter 111 997633810 = 1 ∧ iter 125 8978704289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997633810 ↔ P 8978704289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 124, value 2. -/
theorem cell8_meet : iter 124 997633810 = iter 124 8978704289 := by
  decide +kernel
/-- Cell 9 at j = 3382: u = 675 + 3382*1024 = 3463843, B = 1995173650, arrivals 158/142. -/
theorem cell9_arrivals :
    iter 158 1995173650 = 1 ∧ iter 142 17956562849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1995173650 ↔ P 17956562849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 1995173650 = iter 157 17956562849 := by
  decide +kernel
/-- Cell 10 at j = 3382: u = 163 + 3382*2048 = 6926499, B = 3989663506, arrivals 86/116. -/
theorem cell10_arrivals :
    iter 86 3989663506 = 1 ∧ iter 116 35906971553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3989663506 ↔ P 35906971553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 115, value 2. -/
theorem cell10_meet : iter 115 3989663506 = iter 115 35906971553 := by
  decide +kernel
/-- Cell 11 at j = 3382: u = 1187 + 3382*4096 = 13853859, B = 7979822866, arrivals 217/144. -/
theorem cell11_arrivals :
    iter 217 7979822866 = 1 ∧ iter 144 71818405793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7979822866 ↔ P 71818405793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7979822866 ≠ iter k 71818405793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3382: u = 7331 + 3382*8192 = 27712675, B = 15962500882, arrivals 118/115. -/
theorem cell12_arrivals :
    iter 118 15962500882 = 1 ∧ iter 115 143662507937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15962500882 ↔ P 143662507937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15962500882 ≠ iter k 143662507937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3382: u = 3235 + 3382*16384 = 55413923, B = 31918419730, arrivals 219/219. -/
theorem cell13_arrivals :
    iter 219 31918419730 = 1 ∧ iter 219 287265777569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31918419730 ↔ P 287265777569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 1125938. -/
theorem cell13_meet : iter 56 31918419730 = iter 56 287265777569 := by
  decide +kernel
/-- Cell 14 at j = 3382: u = 11427 + 3382*32768 = 110832803, B = 63839694610, arrivals 117/258. -/
theorem cell14_arrivals :
    iter 117 63839694610 = 1 ∧ iter 258 574557251489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63839694610 ↔ P 574557251489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63839694610 ≠ iter k 574557251489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3382: u = 27811 + 3382*131072 = 443313315, B = 255348469522, arrivals 157/92. -/
theorem cell16_arrivals :
    iter 157 255348469522 = 1 ∧ iter 92 2298136225697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255348469522 ↔ P 2298136225697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 255348469522 ≠ iter k 2298136225697 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3382: u = 224419 + 3382*262144 = 886795427, B = 510794166034, arrivals 93/215. -/
theorem cell17_arrivals :
    iter 93 510794166034 = 1 ∧ iter 215 4597147494305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510794166034 ↔ P 4597147494305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 510794166034 = iter 214 4597147494305 := by
  decide +kernel
/-- Cell 18 at j = 3382: u = 93347 + 3382*524288 = 1773235363, B = 1021383569170, arrivals 124/135. -/
theorem cell18_arrivals :
    iter 124 1021383569170 = 1 ∧ iter 135 9192452122529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021383569170 ↔ P 9192452122529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1021383569170 ≠ iter k 9192452122529 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3382: u = 409824419 + 3382*452984832 = 1532404526243, B = 882665007116050, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 882665007116050 = 1 ∧ iter 229 7943985064044449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882665007116050 ↔ P 7943985064044449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 113, value 4942586. -/
theorem cell28_meet : iter 113 882665007116050 = iter 113 7943985064044449 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3382: [1, 3, 4, 5, 11, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7792786 ≠ iter k 70135073 ∧
    iter k 31174930 ≠ iter k 280574369 ∧
    iter k 62348050 ≠ iter k 561132449 ∧
    iter k 124675858 ≠ iter k 1122082721 ∧
    iter k 7979822866 ≠ iter k 71818405793 ∧
    iter k 15962500882 ≠ iter k 143662507937 ∧
    iter k 63839694610 ≠ iter k 574557251489 ∧
    iter k 255348469522 ≠ iter k 2298136225697 ∧
    iter k 1021383569170 ≠ iter k 9192452122529 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3382

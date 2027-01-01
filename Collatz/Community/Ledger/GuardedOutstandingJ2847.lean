set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2847.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2847, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2847 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2847.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2847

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










/-- Cell 0 at j = 2847: u = 0 + 2847*2 = 5694, B = 3279826, arrivals 136/112. -/
theorem cell0_arrivals :
    iter 136 3279826 = 1 ∧ iter 112 29518433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3279826 ↔ P 29518433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3279826 = iter 135 29518433 := by
  decide +kernel
/-- Cell 1 at j = 2847: u = 1 + 2847*4 = 11389, B = 6560146, arrivals 61/137. -/
theorem cell1_arrivals :
    iter 61 6560146 = 1 ∧ iter 137 59041313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6560146 ↔ P 59041313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 6560146 = iter 136 59041313 := by
  decide +kernel
/-- Cell 2 at j = 2847: u = 7 + 2847*8 = 22783, B = 13123090, arrivals 114/184. -/
theorem cell2_arrivals :
    iter 114 13123090 = 1 ∧ iter 184 118107809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13123090 ↔ P 118107809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 13123090 = iter 183 118107809 := by
  decide +kernel
/-- Cell 3 at j = 2847: u = 11 + 2847*16 = 45563, B = 26244370, arrivals 158/158. -/
theorem cell3_arrivals :
    iter 158 26244370 = 1 ∧ iter 158 236199329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26244370 ↔ P 236199329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 623495. -/
theorem cell3_meet : iter 26 26244370 = iter 26 236199329 := by
  decide +kernel
/-- Cell 4 at j = 2847: u = 19 + 2847*32 = 91123, B = 52486930, arrivals 159/159. -/
theorem cell4_arrivals :
    iter 159 52486930 = 1 ∧ iter 159 472382369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52486930 ↔ P 472382369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 32879. -/
theorem cell4_meet : iter 36 52486930 = iter 36 472382369 := by
  decide +kernel
/-- Cell 5 at j = 2847: u = 3 + 2847*64 = 182211, B = 104953618, arrivals 117/179. -/
theorem cell5_arrivals :
    iter 117 104953618 = 1 ∧ iter 179 944582561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104953618 ↔ P 944582561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 104953618 = iter 178 944582561 := by
  decide +kernel
/-- Cell 6 at j = 2847: u = 99 + 2847*128 = 364515, B = 209960722, arrivals 69/69. -/
theorem cell6_arrivals :
    iter 69 209960722 = 1 ∧ iter 69 1889646497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209960722 ↔ P 1889646497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 1662698. -/
theorem cell6_meet : iter 26 209960722 = iter 26 1889646497 := by
  decide +kernel
/-- Cell 7 at j = 2847: u = 35 + 2847*256 = 728867, B = 419827474, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 419827474 = 1 ∧ iter 189 3778447265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419827474 ↔ P 3778447265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 94567844. -/
theorem cell7_meet : iter 18 419827474 = iter 18 3778447265 := by
  decide +kernel
/-- Cell 8 at j = 2847: u = 419 + 2847*512 = 1458083, B = 839855890, arrivals 163/163. -/
theorem cell8_arrivals :
    iter 163 839855890 = 1 ∧ iter 163 7558703009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839855890 ↔ P 7558703009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 13301786. -/
theorem cell8_meet : iter 25 839855890 = iter 25 7558703009 := by
  decide +kernel
/-- Cell 9 at j = 2847: u = 675 + 2847*1024 = 2916003, B = 1679617810, arrivals 164/99. -/
theorem cell9_arrivals :
    iter 164 1679617810 = 1 ∧ iter 99 15116560289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1679617810 ↔ P 15116560289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1679617810 ≠ iter k 15116560289 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2847: u = 163 + 2847*2048 = 5830819, B = 3358551826, arrivals 154/222. -/
theorem cell10_arrivals :
    iter 154 3358551826 = 1 ∧ iter 222 30226966433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3358551826 ↔ P 30226966433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 3358551826 = iter 221 30226966433 := by
  decide +kernel
/-- Cell 11 at j = 2847: u = 1187 + 2847*4096 = 11662499, B = 6717599506, arrivals 204/123. -/
theorem cell11_arrivals :
    iter 204 6717599506 = 1 ∧ iter 123 60458395553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6717599506 ↔ P 60458395553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6717599506 ≠ iter k 60458395553 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2847: u = 7331 + 2847*8192 = 23329955, B = 13438054162, arrivals 124/148. -/
theorem cell12_arrivals :
    iter 124 13438054162 = 1 ∧ iter 148 120942487457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13438054162 ↔ P 120942487457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 13438054162 = iter 147 120942487457 := by
  decide +kernel
/-- Cell 13 at j = 2847: u = 3235 + 2847*16384 = 46648483, B = 26869526290, arrivals 149/125. -/
theorem cell13_arrivals :
    iter 149 26869526290 = 1 ∧ iter 125 241825736609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26869526290 ↔ P 241825736609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 2. -/
theorem cell13_meet : iter 148 26869526290 = iter 148 241825736609 := by
  decide +kernel
/-- Cell 14 at j = 2847: u = 11427 + 2847*32768 = 93301923, B = 53741907730, arrivals 104/207. -/
theorem cell14_arrivals :
    iter 104 53741907730 = 1 ∧ iter 207 483677169569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53741907730 ↔ P 483677169569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53741907730 ≠ iter k 483677169569 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2847: u = 27811 + 2847*131072 = 373189795, B = 214957322002, arrivals 152/163. -/
theorem cell16_arrivals :
    iter 152 214957322002 = 1 ∧ iter 163 1934615898017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214957322002 ↔ P 1934615898017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 214957322002 ≠ iter k 1934615898017 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2847: u = 224419 + 2847*262144 = 746548387, B = 430011870994, arrivals 107/129. -/
theorem cell17_arrivals :
    iter 107 430011870994 = 1 ∧ iter 129 3870106838945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430011870994 ↔ P 3870106838945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 128, value 2. -/
theorem cell17_meet : iter 128 430011870994 = iter 128 3870106838945 := by
  decide +kernel
/-- Cell 18 at j = 2847: u = 93347 + 2847*524288 = 1492741283, B = 859818979090, arrivals 192/211. -/
theorem cell18_arrivals :
    iter 192 859818979090 = 1 ∧ iter 211 7738370811809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859818979090 ↔ P 7738370811809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 859818979090 ≠ iter k 7738370811809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2847: u = 409824419 + 2847*452984832 = 1290057641123, B = 743073201286930, arrivals 219/392. -/
theorem cell28_arrivals :
    iter 219 743073201286930 = 1 ∧ iter 392 6687658811582369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743073201286930 ↔ P 6687658811582369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 743073201286930 ≠ iter k 6687658811582369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2847: [9, 11, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1679617810 ≠ iter k 15116560289 ∧
    iter k 6717599506 ≠ iter k 60458395553 ∧
    iter k 53741907730 ≠ iter k 483677169569 ∧
    iter k 214957322002 ≠ iter k 1934615898017 ∧
    iter k 859818979090 ≠ iter k 7738370811809 ∧
    iter k 743073201286930 ≠ iter k 6687658811582369 :=
  ⟨cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2847

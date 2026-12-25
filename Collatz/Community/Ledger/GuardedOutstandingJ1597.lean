set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1597.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1597, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1597 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1597.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1597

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










/-- Cell 0 at j = 1597: u = 0 + 1597*2 = 3194, B = 1839826, arrivals 67/94. -/
theorem cell0_arrivals :
    iter 67 1839826 = 1 ∧ iter 94 16558433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1839826 ↔ P 16558433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1839826 ≠ iter k 16558433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1597: u = 1 + 1597*4 = 6389, B = 3680146, arrivals 133/133. -/
theorem cell1_arrivals :
    iter 133 3680146 = 1 ∧ iter 133 33121313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3680146 ↔ P 33121313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 20. -/
theorem cell1_meet : iter 127 3680146 = iter 127 33121313 := by
  decide +kernel
/-- Cell 2 at j = 1597: u = 7 + 1597*8 = 12783, B = 7363090, arrivals 61/134. -/
theorem cell2_arrivals :
    iter 61 7363090 = 1 ∧ iter 134 66267809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7363090 ↔ P 66267809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7363090 ≠ iter k 66267809 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1597: u = 11 + 1597*16 = 25563, B = 14724370, arrivals 108/97. -/
theorem cell3_arrivals :
    iter 108 14724370 = 1 ∧ iter 97 132519329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14724370 ↔ P 132519329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14724370 ≠ iter k 132519329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1597: u = 19 + 1597*32 = 51123, B = 29446930, arrivals 136/147. -/
theorem cell4_arrivals :
    iter 136 29446930 = 1 ∧ iter 147 265022369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29446930 ↔ P 265022369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29446930 ≠ iter k 265022369 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1597: u = 3 + 1597*64 = 102211, B = 58873618, arrivals 202/83. -/
theorem cell5_arrivals :
    iter 202 58873618 = 1 ∧ iter 83 529862561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58873618 ↔ P 529862561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 58873618 ≠ iter k 529862561 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1597: u = 99 + 1597*128 = 204515, B = 117800722, arrivals 100/203. -/
theorem cell6_arrivals :
    iter 100 117800722 = 1 ∧ iter 203 1060206497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117800722 ↔ P 1060206497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 117800722 ≠ iter k 1060206497 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1597: u = 35 + 1597*256 = 408867, B = 235507474, arrivals 101/177. -/
theorem cell7_arrivals :
    iter 101 235507474 = 1 ∧ iter 177 2119567265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235507474 ↔ P 2119567265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 176, value 2. -/
theorem cell7_meet : iter 176 235507474 = iter 176 2119567265 := by
  decide +kernel
/-- Cell 8 at j = 1597: u = 419 + 1597*512 = 818083, B = 471215890, arrivals 178/132. -/
theorem cell8_arrivals :
    iter 178 471215890 = 1 ∧ iter 132 4240943009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471215890 ↔ P 4240943009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 177, value 2. -/
theorem cell8_meet : iter 177 471215890 = iter 177 4240943009 := by
  decide +kernel
/-- Cell 9 at j = 1597: u = 675 + 1597*1024 = 1636003, B = 942337810, arrivals 263/179. -/
theorem cell9_arrivals :
    iter 263 942337810 = 1 ∧ iter 179 8481040289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942337810 ↔ P 8481040289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 262, value 2. -/
theorem cell9_meet : iter 262 942337810 = iter 262 8481040289 := by
  decide +kernel
/-- Cell 10 at j = 1597: u = 163 + 1597*2048 = 3270819, B = 1883991826, arrivals 88/88. -/
theorem cell10_arrivals :
    iter 88 1883991826 = 1 ∧ iter 88 16955926433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1883991826 ↔ P 16955926433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 46, value 840170. -/
theorem cell10_meet : iter 46 1883991826 = iter 46 16955926433 := by
  decide +kernel
/-- Cell 11 at j = 1597: u = 1187 + 1597*4096 = 6542499, B = 3768479506, arrivals 143/143. -/
theorem cell11_arrivals :
    iter 143 3768479506 = 1 ∧ iter 143 33916315553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3768479506 ↔ P 33916315553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 78, value 1364330. -/
theorem cell11_meet : iter 78 3768479506 = iter 78 33916315553 := by
  decide +kernel
/-- Cell 12 at j = 1597: u = 7331 + 1597*8192 = 13089955, B = 7539814162, arrivals 106/209. -/
theorem cell12_arrivals :
    iter 106 7539814162 = 1 ∧ iter 209 67858327457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7539814162 ↔ P 67858327457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7539814162 ≠ iter k 67858327457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1597: u = 3235 + 1597*16384 = 26168483, B = 15073046290, arrivals 210/229. -/
theorem cell13_arrivals :
    iter 210 15073046290 = 1 ∧ iter 229 135657416609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15073046290 ↔ P 135657416609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15073046290 ≠ iter k 135657416609 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1597: u = 11427 + 1597*32768 = 52341923, B = 30148947730, arrivals 157/192. -/
theorem cell14_arrivals :
    iter 157 30148947730 = 1 ∧ iter 192 271340529569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30148947730 ↔ P 271340529569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30148947730 ≠ iter k 271340529569 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1597: u = 27811 + 1597*131072 = 209349795, B = 120585482002, arrivals 110/208. -/
theorem cell16_arrivals :
    iter 110 120585482002 = 1 ∧ iter 208 1085269338017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120585482002 ↔ P 1085269338017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 207, value 2. -/
theorem cell16_meet : iter 207 120585482002 = iter 207 1085269338017 := by
  decide +kernel
/-- Cell 17 at j = 1597: u = 224419 + 1597*262144 = 418868387, B = 241268190994, arrivals 160/160. -/
theorem cell17_arrivals :
    iter 160 241268190994 = 1 ∧ iter 160 2171413718945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241268190994 ↔ P 2171413718945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 8510852. -/
theorem cell17_meet : iter 56 241268190994 = iter 56 2171413718945 := by
  decide +kernel
/-- Cell 18 at j = 1597: u = 93347 + 1597*524288 = 837381283, B = 482331619090, arrivals 215/150. -/
theorem cell18_arrivals :
    iter 215 482331619090 = 1 ∧ iter 150 4340984571809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482331619090 ↔ P 4340984571809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 482331619090 ≠ iter k 4340984571809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1597: u = 409824419 + 1597*452984832 = 723826601123, B = 416924122246930, arrivals 136/220. -/
theorem cell28_arrivals :
    iter 136 416924122246930 = 1 ∧ iter 220 3752317100222369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416924122246930 ↔ P 3752317100222369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 219, value 2. -/
theorem cell28_meet : iter 219 416924122246930 = iter 219 3752317100222369 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1597: [0, 2, 3, 4, 5, 6, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1839826 ≠ iter k 16558433 ∧
    iter k 7363090 ≠ iter k 66267809 ∧
    iter k 14724370 ≠ iter k 132519329 ∧
    iter k 29446930 ≠ iter k 265022369 ∧
    iter k 58873618 ≠ iter k 529862561 ∧
    iter k 117800722 ≠ iter k 1060206497 ∧
    iter k 7539814162 ≠ iter k 67858327457 ∧
    iter k 15073046290 ≠ iter k 135657416609 ∧
    iter k 30148947730 ≠ iter k 271340529569 ∧
    iter k 482331619090 ≠ iter k 4340984571809 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1597

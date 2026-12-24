set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1007.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1007, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1007 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1007.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1007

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










/-- Cell 0 at j = 1007: u = 0 + 1007*2 = 2014, B = 1160146, arrivals 68/68. -/
theorem cell0_arrivals :
    iter 68 1160146 = 1 ∧ iter 68 10441313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1160146 ↔ P 10441313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 24500. -/
theorem cell0_meet : iter 23 1160146 = iter 23 10441313 := by
  decide +kernel
/-- Cell 1 at j = 1007: u = 1 + 1007*4 = 4029, B = 2320786, arrivals 88/134. -/
theorem cell1_arrivals :
    iter 88 2320786 = 1 ∧ iter 134 20887073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2320786 ↔ P 20887073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 2320786 = iter 133 20887073 := by
  decide +kernel
/-- Cell 2 at j = 1007: u = 7 + 1007*8 = 8063, B = 4644370, arrivals 108/70. -/
theorem cell2_arrivals :
    iter 108 4644370 = 1 ∧ iter 70 41799329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4644370 ↔ P 41799329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 4644370 = iter 107 41799329 := by
  decide +kernel
/-- Cell 3 at j = 1007: u = 11 + 1007*16 = 16123, B = 9286930, arrivals 71/128. -/
theorem cell3_arrivals :
    iter 71 9286930 = 1 ∧ iter 128 83582369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9286930 ↔ P 83582369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9286930 ≠ iter k 83582369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1007: u = 19 + 1007*32 = 32243, B = 18572050, arrivals 72/110. -/
theorem cell4_arrivals :
    iter 72 18572050 = 1 ∧ iter 110 167148449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18572050 ↔ P 167148449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 2. -/
theorem cell4_meet : iter 109 18572050 = iter 109 167148449 := by
  decide +kernel
/-- Cell 5 at j = 1007: u = 3 + 1007*64 = 64451, B = 37123858, arrivals 141/111. -/
theorem cell5_arrivals :
    iter 141 37123858 = 1 ∧ iter 111 334114721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37123858 ↔ P 334114721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 37123858 = iter 140 334114721 := by
  decide +kernel
/-- Cell 6 at j = 1007: u = 99 + 1007*128 = 128995, B = 74301202, arrivals 123/131. -/
theorem cell6_arrivals :
    iter 123 74301202 = 1 ∧ iter 131 668710817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74301202 ↔ P 668710817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 74301202 = iter 130 668710817 := by
  decide +kernel
/-- Cell 7 at j = 1007: u = 35 + 1007*256 = 257827, B = 148508434, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 148508434 = 1 ∧ iter 113 1336575905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148508434 ↔ P 1336575905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 33452129. -/
theorem cell7_meet : iter 18 148508434 = iter 18 1336575905 := by
  decide +kernel
/-- Cell 8 at j = 1007: u = 419 + 1007*512 = 516003, B = 297217810, arrivals 133/171. -/
theorem cell8_arrivals :
    iter 133 297217810 = 1 ∧ iter 171 2674960289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297217810 ↔ P 2674960289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 297217810 = iter 170 2674960289 := by
  decide +kernel
/-- Cell 9 at j = 1007: u = 675 + 1007*1024 = 1031843, B = 594341650, arrivals 115/199. -/
theorem cell9_arrivals :
    iter 115 594341650 = 1 ∧ iter 199 5349074849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594341650 ↔ P 5349074849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 198, value 2. -/
theorem cell9_meet : iter 198 594341650 = iter 198 5349074849 := by
  decide +kernel
/-- Cell 10 at j = 1007: u = 163 + 1007*2048 = 2062499, B = 1187999506, arrivals 173/127. -/
theorem cell10_arrivals :
    iter 173 1187999506 = 1 ∧ iter 127 10691995553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187999506 ↔ P 10691995553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 1187999506 = iter 172 10691995553 := by
  decide +kernel
/-- Cell 11 at j = 1007: u = 1187 + 1007*4096 = 4125859, B = 2376494866, arrivals 163/201. -/
theorem cell11_arrivals :
    iter 163 2376494866 = 1 ∧ iter 201 21388453793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2376494866 ↔ P 21388453793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 2376494866 = iter 200 21388453793 := by
  decide +kernel
/-- Cell 12 at j = 1007: u = 7331 + 1007*8192 = 8256675, B = 4755844882, arrivals 80/221. -/
theorem cell12_arrivals :
    iter 80 4755844882 = 1 ∧ iter 221 42802603937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4755844882 ↔ P 42802603937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4755844882 ≠ iter k 42802603937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1007: u = 3235 + 1007*16384 = 16501923, B = 9505107730, arrivals 157/119. -/
theorem cell13_arrivals :
    iter 157 9505107730 = 1 ∧ iter 119 85545969569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9505107730 ↔ P 85545969569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 2. -/
theorem cell13_meet : iter 156 9505107730 = iter 156 85545969569 := by
  decide +kernel
/-- Cell 14 at j = 1007: u = 11427 + 1007*32768 = 33008803, B = 19013070610, arrivals 166/147. -/
theorem cell14_arrivals :
    iter 166 19013070610 = 1 ∧ iter 147 171117635489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19013070610 ↔ P 171117635489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19013070610 ≠ iter k 171117635489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1007: u = 27811 + 1007*131072 = 132017315, B = 76041973522, arrivals 122/355. -/
theorem cell16_arrivals :
    iter 122 76041973522 = 1 ∧ iter 355 684377761697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76041973522 ↔ P 684377761697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 76041973522 ≠ iter k 684377761697 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1007: u = 224419 + 1007*262144 = 264203427, B = 152181174034, arrivals 123/226. -/
theorem cell17_arrivals :
    iter 123 152181174034 = 1 ∧ iter 226 1369630566305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152181174034 ↔ P 1369630566305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 152181174034 ≠ iter k 1369630566305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1007: u = 93347 + 1007*524288 = 528051363, B = 304157585170, arrivals 124/124. -/
theorem cell18_arrivals :
    iter 124 304157585170 = 1 ∧ iter 124 2737418266529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304157585170 ↔ P 2737418266529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 109, value 38. -/
theorem cell18_meet : iter 109 304157585170 = iter 109 2737418266529 := by
  decide +kernel
/-- Cell 28 at j = 1007: u = 409824419 + 1007*452984832 = 456565550243, B = 262981756940050, arrivals 270/292. -/
theorem cell28_arrivals :
    iter 270 262981756940050 = 1 ∧ iter 292 2366835812460449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262981756940050 ↔ P 2366835812460449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 291, value 2. -/
theorem cell28_meet : iter 291 262981756940050 = iter 291 2366835812460449 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1007: [3, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9286930 ≠ iter k 83582369 ∧
    iter k 4755844882 ≠ iter k 42802603937 ∧
    iter k 19013070610 ≠ iter k 171117635489 ∧
    iter k 76041973522 ≠ iter k 684377761697 ∧
    iter k 152181174034 ≠ iter k 1369630566305 :=
  ⟨cell3_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1007

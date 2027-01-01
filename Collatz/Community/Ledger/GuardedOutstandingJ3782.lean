set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3782.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3782, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3782 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3782.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3782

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










/-- Cell 0 at j = 3782: u = 0 + 3782*2 = 7564, B = 4356946, arrivals 119/222. -/
theorem cell0_arrivals :
    iter 119 4356946 = 1 ∧ iter 222 39212513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4356946 ↔ P 39212513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4356946 ≠ iter k 39212513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3782: u = 1 + 3782*4 = 15129, B = 8714386, arrivals 82/204. -/
theorem cell1_arrivals :
    iter 82 8714386 = 1 ∧ iter 204 78429473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8714386 ↔ P 78429473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 203, value 2. -/
theorem cell1_meet : iter 203 8714386 = iter 203 78429473 := by
  decide +kernel
/-- Cell 2 at j = 3782: u = 7 + 3782*8 = 30263, B = 17431570, arrivals 178/167. -/
theorem cell2_arrivals :
    iter 178 17431570 = 1 ∧ iter 167 156884129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17431570 ↔ P 156884129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17431570 ≠ iter k 156884129 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3782: u = 11 + 3782*16 = 60523, B = 34861330, arrivals 149/141. -/
theorem cell3_arrivals :
    iter 149 34861330 = 1 ∧ iter 141 313751969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34861330 ↔ P 313751969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 34861330 = iter 148 313751969 := by
  decide +kernel
/-- Cell 4 at j = 3782: u = 19 + 3782*32 = 121043, B = 69720850, arrivals 88/150. -/
theorem cell4_arrivals :
    iter 88 69720850 = 1 ∧ iter 150 627487649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69720850 ↔ P 627487649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 69720850 = iter 149 627487649 := by
  decide +kernel
/-- Cell 5 at j = 3782: u = 3 + 3782*64 = 242051, B = 139421458, arrivals 78/78. -/
theorem cell5_arrivals :
    iter 78 139421458 = 1 ∧ iter 78 1254793121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139421458 ↔ P 1254793121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 82901. -/
theorem cell5_meet : iter 44 139421458 = iter 44 1254793121 := by
  decide +kernel
/-- Cell 6 at j = 3782: u = 99 + 3782*128 = 484195, B = 278896402, arrivals 125/152. -/
theorem cell6_arrivals :
    iter 125 278896402 = 1 ∧ iter 152 2510067617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278896402 ↔ P 2510067617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278896402 ≠ iter k 2510067617 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3782: u = 35 + 3782*256 = 968227, B = 557698834, arrivals 126/210. -/
theorem cell7_arrivals :
    iter 126 557698834 = 1 ∧ iter 210 5019289505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557698834 ↔ P 5019289505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 209, value 2. -/
theorem cell7_meet : iter 209 557698834 = iter 209 5019289505 := by
  decide +kernel
/-- Cell 8 at j = 3782: u = 419 + 3782*512 = 1936803, B = 1115598610, arrivals 211/92. -/
theorem cell8_arrivals :
    iter 211 1115598610 = 1 ∧ iter 92 10040387489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115598610 ↔ P 10040387489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1115598610 ≠ iter k 10040387489 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3782: u = 675 + 3782*1024 = 3873443, B = 2231103250, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2231103250 = 1 ∧ iter 155 20079929249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2231103250 ↔ P 20079929249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 85, value 6311. -/
theorem cell9_meet : iter 85 2231103250 = iter 85 20079929249 := by
  decide +kernel
/-- Cell 10 at j = 3782: u = 163 + 3782*2048 = 7745699, B = 4461522706, arrivals 129/148. -/
theorem cell10_arrivals :
    iter 129 4461522706 = 1 ∧ iter 148 40153704353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4461522706 ↔ P 40153704353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4461522706 ≠ iter k 40153704353 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3782: u = 1187 + 3782*4096 = 15492259, B = 8923541266, arrivals 92/149. -/
theorem cell11_arrivals :
    iter 92 8923541266 = 1 ∧ iter 149 80311871393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8923541266 ↔ P 80311871393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8923541266 ≠ iter k 80311871393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3782: u = 7331 + 3782*8192 = 30989475, B = 17849937682, arrivals 131/188. -/
theorem cell12_arrivals :
    iter 131 17849937682 = 1 ∧ iter 188 160649439137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17849937682 ↔ P 160649439137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17849937682 ≠ iter k 160649439137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3782: u = 3235 + 3782*16384 = 61967523, B = 35693293330, arrivals 97/216. -/
theorem cell13_arrivals :
    iter 97 35693293330 = 1 ∧ iter 216 321239639969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35693293330 ↔ P 321239639969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35693293330 ≠ iter k 321239639969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3782: u = 11427 + 3782*32768 = 123940003, B = 71389441810, arrivals 133/98. -/
theorem cell14_arrivals :
    iter 133 71389441810 = 1 ∧ iter 98 642504976289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71389441810 ↔ P 642504976289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71389441810 ≠ iter k 642504976289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3782: u = 27811 + 3782*131072 = 495742115, B = 285547458322, arrivals 100/100. -/
theorem cell16_arrivals :
    iter 100 285547458322 = 1 ∧ iter 100 2569927124897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285547458322 ↔ P 2569927124897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 679148633. -/
theorem cell16_meet : iter 42 285547458322 = iter 42 2569927124897 := by
  decide +kernel
/-- Cell 17 at j = 3782: u = 224419 + 3782*262144 = 991653027, B = 571192143634, arrivals 163/182. -/
theorem cell17_arrivals :
    iter 163 571192143634 = 1 ∧ iter 182 5140729292705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571192143634 ↔ P 5140729292705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 571192143634 ≠ iter k 5140729292705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3782: u = 93347 + 3782*524288 = 1982950563, B = 1142179524370, arrivals 137/183. -/
theorem cell18_arrivals :
    iter 137 1142179524370 = 1 ∧ iter 183 10279615719329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1142179524370 ↔ P 10279615719329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1142179524370 = iter 182 10279615719329 := by
  decide +kernel
/-- Cell 28 at j = 3782: u = 409824419 + 3782*452984832 = 1713598459043, B = 987032712408850, arrivals 245/226. -/
theorem cell28_arrivals :
    iter 245 987032712408850 = 1 ∧ iter 226 8883294411679649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987032712408850 ↔ P 8883294411679649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 987032712408850 ≠ iter k 8883294411679649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3782: [0, 2, 6, 8, 10, 11, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4356946 ≠ iter k 39212513 ∧
    iter k 17431570 ≠ iter k 156884129 ∧
    iter k 278896402 ≠ iter k 2510067617 ∧
    iter k 1115598610 ≠ iter k 10040387489 ∧
    iter k 4461522706 ≠ iter k 40153704353 ∧
    iter k 8923541266 ≠ iter k 80311871393 ∧
    iter k 17849937682 ≠ iter k 160649439137 ∧
    iter k 35693293330 ≠ iter k 321239639969 ∧
    iter k 71389441810 ≠ iter k 642504976289 ∧
    iter k 571192143634 ≠ iter k 5140729292705 ∧
    iter k 987032712408850 ≠ iter k 8883294411679649 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3782

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2367.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2367, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2367 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2367.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2367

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










/-- Cell 0 at j = 2367: u = 0 + 2367*2 = 4734, B = 2726866, arrivals 77/123. -/
theorem cell0_arrivals :
    iter 77 2726866 = 1 ∧ iter 123 24541793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2726866 ↔ P 24541793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 2726866 = iter 122 24541793 := by
  decide +kernel
/-- Cell 1 at j = 2367: u = 1 + 2367*4 = 9469, B = 5454226, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 5454226 = 1 ∧ iter 75 49088033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5454226 ↔ P 49088033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 97184. -/
theorem cell1_meet : iter 28 5454226 = iter 28 49088033 := by
  decide +kernel
/-- Cell 2 at j = 2367: u = 7 + 2367*8 = 18943, B = 10911250, arrivals 76/128. -/
theorem cell2_arrivals :
    iter 76 10911250 = 1 ∧ iter 128 98201249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10911250 ↔ P 98201249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 10911250 = iter 127 98201249 := by
  decide +kernel
/-- Cell 3 at j = 2367: u = 11 + 2367*16 = 37883, B = 21820690, arrivals 80/107. -/
theorem cell3_arrivals :
    iter 80 21820690 = 1 ∧ iter 107 196386209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21820690 ↔ P 196386209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21820690 ≠ iter k 196386209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2367: u = 19 + 2367*32 = 75763, B = 43639570, arrivals 81/200. -/
theorem cell4_arrivals :
    iter 81 43639570 = 1 ∧ iter 200 392756129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43639570 ↔ P 392756129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43639570 ≠ iter k 392756129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2367: u = 3 + 2367*64 = 151491, B = 87258898, arrivals 109/109. -/
theorem cell5_arrivals :
    iter 109 87258898 = 1 ∧ iter 109 785330081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87258898 ↔ P 785330081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 91, value 938. -/
theorem cell5_meet : iter 91 87258898 = iter 91 785330081 := by
  decide +kernel
/-- Cell 6 at j = 2367: u = 99 + 2367*128 = 303075, B = 174571282, arrivals 83/110. -/
theorem cell6_arrivals :
    iter 83 174571282 = 1 ∧ iter 110 1571141537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174571282 ↔ P 1571141537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 174571282 ≠ iter k 1571141537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2367: u = 35 + 2367*256 = 605987, B = 349048594, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 349048594 = 1 ∧ iter 130 3141437345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349048594 ↔ P 3141437345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 78624614. -/
theorem cell7_meet : iter 18 349048594 = iter 18 3141437345 := by
  decide +kernel
/-- Cell 8 at j = 2367: u = 419 + 2367*512 = 1212323, B = 698298130, arrivals 120/82. -/
theorem cell8_arrivals :
    iter 120 698298130 = 1 ∧ iter 82 6284683169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698298130 ↔ P 6284683169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 119, value 2. -/
theorem cell8_meet : iter 119 698298130 = iter 119 6284683169 := by
  decide +kernel
/-- Cell 9 at j = 2367: u = 675 + 2367*1024 = 2424483, B = 1396502290, arrivals 135/86. -/
theorem cell9_arrivals :
    iter 135 1396502290 = 1 ∧ iter 86 12568520609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1396502290 ↔ P 12568520609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1396502290 ≠ iter k 12568520609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2367: u = 163 + 2367*2048 = 4847779, B = 2792320786, arrivals 133/114. -/
theorem cell10_arrivals :
    iter 133 2792320786 = 1 ∧ iter 114 25130887073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2792320786 ↔ P 25130887073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2792320786 ≠ iter k 25130887073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2367: u = 1187 + 2367*4096 = 9696419, B = 5585137426, arrivals 161/207. -/
theorem cell11_arrivals :
    iter 161 5585137426 = 1 ∧ iter 207 50266236833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5585137426 ↔ P 50266236833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 206, value 2. -/
theorem cell11_meet : iter 206 5585137426 = iter 206 50266236833 := by
  decide +kernel
/-- Cell 12 at j = 2367: u = 7331 + 2367*8192 = 19397795, B = 11173130002, arrivals 265/162. -/
theorem cell12_arrivals :
    iter 265 11173130002 = 1 ∧ iter 162 100558170017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11173130002 ↔ P 100558170017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11173130002 ≠ iter k 100558170017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2367: u = 3235 + 2367*16384 = 38784163, B = 22339677970, arrivals 144/139. -/
theorem cell13_arrivals :
    iter 144 22339677970 = 1 ∧ iter 139 201057101729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22339677970 ↔ P 201057101729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22339677970 ≠ iter k 201057101729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2367: u = 11427 + 2367*32768 = 77573283, B = 44682211090, arrivals 118/210. -/
theorem cell14_arrivals :
    iter 118 44682211090 = 1 ∧ iter 210 402139899809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44682211090 ↔ P 402139899809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 44682211090 = iter 209 402139899809 := by
  decide +kernel
/-- Cell 16 at j = 2367: u = 27811 + 2367*131072 = 310275235, B = 178718535442, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 178718535442 = 1 ∧ iter 158 1608466818977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178718535442 ↔ P 1608466818977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 118, value 22799. -/
theorem cell16_meet : iter 118 178718535442 = iter 118 1608466818977 := by
  decide +kernel
/-- Cell 17 at j = 2367: u = 224419 + 2367*262144 = 620719267, B = 357534297874, arrivals 129/143. -/
theorem cell17_arrivals :
    iter 129 357534297874 = 1 ∧ iter 143 3217808680865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357534297874 ↔ P 3217808680865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 2. -/
theorem cell17_meet : iter 142 357534297874 = iter 142 3217808680865 := by
  decide +kernel
/-- Cell 18 at j = 2367: u = 93347 + 2367*524288 = 1241083043, B = 714863832850, arrivals 149/168. -/
theorem cell18_arrivals :
    iter 149 714863832850 = 1 ∧ iter 168 6433774495649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714863832850 ↔ P 6433774495649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 714863832850 ≠ iter k 6433774495649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2367: u = 409824419 + 2367*452984832 = 1072624921763, B = 617831954935570, arrivals 165/181. -/
theorem cell28_arrivals :
    iter 165 617831954935570 = 1 ∧ iter 181 5560487594420129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617831954935570 ↔ P 5560487594420129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 180, value 2. -/
theorem cell28_meet : iter 180 617831954935570 = iter 180 5560487594420129 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2367: [3, 4, 6, 9, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21820690 ≠ iter k 196386209 ∧
    iter k 43639570 ≠ iter k 392756129 ∧
    iter k 174571282 ≠ iter k 1571141537 ∧
    iter k 1396502290 ≠ iter k 12568520609 ∧
    iter k 2792320786 ≠ iter k 25130887073 ∧
    iter k 11173130002 ≠ iter k 100558170017 ∧
    iter k 22339677970 ≠ iter k 201057101729 ∧
    iter k 714863832850 ≠ iter k 6433774495649 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2367

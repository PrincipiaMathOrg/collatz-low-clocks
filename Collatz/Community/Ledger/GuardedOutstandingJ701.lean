set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 701.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 701, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 701 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 701.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ701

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










/-- Cell 0 at j = 701: u = 0 + 701*2 = 1402, B = 807634, arrivals 50/96. -/
theorem cell0_arrivals :
    iter 50 807634 = 1 ∧ iter 96 7268705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807634 ↔ P 7268705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 807634 = iter 95 7268705 := by
  decide +kernel
/-- Cell 1 at j = 701: u = 1 + 701*4 = 2805, B = 1615762, arrivals 51/146. -/
theorem cell1_arrivals :
    iter 51 1615762 = 1 ∧ iter 146 14541857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1615762 ↔ P 14541857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1615762 ≠ iter k 14541857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 701: u = 7 + 701*8 = 5615, B = 3234322, arrivals 136/201. -/
theorem cell2_arrivals :
    iter 136 3234322 = 1 ∧ iter 201 29108897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3234322 ↔ P 29108897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3234322 ≠ iter k 29108897 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 701: u = 11 + 701*16 = 11227, B = 6466834, arrivals 137/132. -/
theorem cell3_arrivals :
    iter 137 6466834 = 1 ∧ iter 132 58201505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6466834 ↔ P 58201505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6466834 ≠ iter k 58201505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 701: u = 19 + 701*32 = 22451, B = 12931858, arrivals 133/81. -/
theorem cell4_arrivals :
    iter 133 12931858 = 1 ∧ iter 81 116386721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12931858 ↔ P 116386721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 12931858 = iter 132 116386721 := by
  decide +kernel
/-- Cell 5 at j = 701: u = 3 + 701*64 = 44867, B = 25843474, arrivals 204/204. -/
theorem cell5_arrivals :
    iter 204 25843474 = 1 ∧ iter 204 232591265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25843474 ↔ P 232591265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 233381. -/
theorem cell5_meet : iter 48 25843474 = iter 48 232591265 := by
  decide +kernel
/-- Cell 6 at j = 701: u = 99 + 701*128 = 89827, B = 51740434, arrivals 159/86. -/
theorem cell6_arrivals :
    iter 159 51740434 = 1 ∧ iter 86 465663905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51740434 ↔ P 465663905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 51740434 ≠ iter k 465663905 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 701: u = 35 + 701*256 = 179491, B = 103386898, arrivals 84/114. -/
theorem cell7_arrivals :
    iter 84 103386898 = 1 ∧ iter 114 930482081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103386898 ↔ P 930482081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 113, value 2. -/
theorem cell7_meet : iter 113 103386898 = iter 113 930482081 := by
  decide +kernel
/-- Cell 8 at j = 701: u = 419 + 701*512 = 359331, B = 206974738, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 206974738 = 1 ∧ iter 161 1862772641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206974738 ↔ P 1862772641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 80, value 695. -/
theorem cell8_meet : iter 80 206974738 = iter 80 1862772641 := by
  decide +kernel
/-- Cell 9 at j = 701: u = 675 + 701*1024 = 718499, B = 413855506, arrivals 86/138. -/
theorem cell9_arrivals :
    iter 86 413855506 = 1 ∧ iter 138 3724699553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413855506 ↔ P 3724699553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 137, value 2. -/
theorem cell9_meet : iter 137 413855506 = iter 137 3724699553 := by
  decide +kernel
/-- Cell 10 at j = 701: u = 163 + 701*2048 = 1435811, B = 827027218, arrivals 106/139. -/
theorem cell10_arrivals :
    iter 106 827027218 = 1 ∧ iter 139 7443244961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827027218 ↔ P 7443244961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 827027218 ≠ iter k 7443244961 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 701: u = 1187 + 701*4096 = 2872483, B = 1654550290, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 1654550290 = 1 ∧ iter 118 14890952609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1654550290 ↔ P 14890952609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 62327. -/
theorem cell11_meet : iter 67 1654550290 = iter 67 14890952609 := by
  decide +kernel
/-- Cell 12 at j = 701: u = 7331 + 701*8192 = 5749923, B = 3311955730, arrivals 92/211. -/
theorem cell12_arrivals :
    iter 92 3311955730 = 1 ∧ iter 211 29807601569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3311955730 ↔ P 29807601569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3311955730 ≠ iter k 29807601569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 701: u = 3235 + 701*16384 = 11488419, B = 6617329426, arrivals 109/128. -/
theorem cell13_arrivals :
    iter 109 6617329426 = 1 ∧ iter 128 59555964833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6617329426 ↔ P 59555964833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6617329426 ≠ iter k 59555964833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 701: u = 11427 + 701*32768 = 22981795, B = 13237514002, arrivals 121/121. -/
theorem cell14_arrivals :
    iter 121 13237514002 = 1 ∧ iter 121 119137626017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13237514002 ↔ P 119137626017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 1262216. -/
theorem cell14_meet : iter 72 13237514002 = iter 72 119137626017 := by
  decide +kernel
/-- Cell 16 at j = 701: u = 27811 + 701*131072 = 91909283, B = 52939747090, arrivals 112/123. -/
theorem cell16_arrivals :
    iter 112 52939747090 = 1 ∧ iter 123 476457723809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52939747090 ↔ P 476457723809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 52939747090 ≠ iter k 476457723809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 701: u = 224419 + 701*262144 = 183987363, B = 105976721170, arrivals 170/162. -/
theorem cell17_arrivals :
    iter 170 105976721170 = 1 ∧ iter 162 953790490529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105976721170 ↔ P 953790490529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 105976721170 = iter 169 953790490529 := by
  decide +kernel
/-- Cell 18 at j = 701: u = 93347 + 701*524288 = 367619235, B = 211748679442, arrivals 114/87. -/
theorem cell18_arrivals :
    iter 114 211748679442 = 1 ∧ iter 87 1905738114977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211748679442 ↔ P 1905738114977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 211748679442 ≠ iter k 1905738114977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 701: u = 409824419 + 701*452984832 = 317952191651, B = 183140462391058, arrivals 184/184. -/
theorem cell28_arrivals :
    iter 184 183140462391058 = 1 ∧ iter 184 1648264161519521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183140462391058 ↔ P 1648264161519521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 3828365471. -/
theorem cell28_meet : iter 52 183140462391058 = iter 52 1648264161519521 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 701: [1, 2, 3, 6, 10, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1615762 ≠ iter k 14541857 ∧
    iter k 3234322 ≠ iter k 29108897 ∧
    iter k 6466834 ≠ iter k 58201505 ∧
    iter k 51740434 ≠ iter k 465663905 ∧
    iter k 827027218 ≠ iter k 7443244961 ∧
    iter k 3311955730 ≠ iter k 29807601569 ∧
    iter k 6617329426 ≠ iter k 59555964833 ∧
    iter k 52939747090 ≠ iter k 476457723809 ∧
    iter k 211748679442 ≠ iter k 1905738114977 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ701

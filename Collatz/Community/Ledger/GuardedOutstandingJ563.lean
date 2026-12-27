set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 563.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 563, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 563 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 563.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ563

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










/-- Cell 0 at j = 563: u = 0 + 563*2 = 1126, B = 648658, arrivals 132/121. -/
theorem cell0_arrivals :
    iter 132 648658 = 1 ∧ iter 121 5837921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648658 ↔ P 5837921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 648658 ≠ iter k 5837921 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 563: u = 1 + 563*4 = 2253, B = 1297810, arrivals 49/65. -/
theorem cell1_arrivals :
    iter 49 1297810 = 1 ∧ iter 65 11680289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1297810 ↔ P 11680289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 64, value 2. -/
theorem cell1_meet : iter 64 1297810 = iter 64 11680289 := by
  decide +kernel
/-- Cell 2 at j = 563: u = 7 + 563*8 = 4511, B = 2598418, arrivals 134/104. -/
theorem cell2_arrivals :
    iter 134 2598418 = 1 ∧ iter 104 23385761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2598418 ↔ P 23385761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 2598418 = iter 133 23385761 := by
  decide +kernel
/-- Cell 3 at j = 563: u = 11 + 563*16 = 9019, B = 5195026, arrivals 67/108. -/
theorem cell3_arrivals :
    iter 67 5195026 = 1 ∧ iter 108 46755233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5195026 ↔ P 46755233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5195026 ≠ iter k 46755233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 563: u = 19 + 563*32 = 18035, B = 10388242, arrivals 106/174. -/
theorem cell4_arrivals :
    iter 106 10388242 = 1 ∧ iter 174 93494177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10388242 ↔ P 93494177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 173, value 2. -/
theorem cell4_meet : iter 173 10388242 = iter 173 93494177 := by
  decide +kernel
/-- Cell 5 at j = 563: u = 3 + 563*64 = 36035, B = 20756242, arrivals 118/153. -/
theorem cell5_arrivals :
    iter 118 20756242 = 1 ∧ iter 153 186806177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20756242 ↔ P 186806177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 20756242 ≠ iter k 186806177 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 563: u = 99 + 563*128 = 72163, B = 41565970, arrivals 73/73. -/
theorem cell6_arrivals :
    iter 73 41565970 = 1 ∧ iter 73 374093729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41565970 ↔ P 374093729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 24716. -/
theorem cell6_meet : iter 44 41565970 = iter 44 374093729 := by
  decide +kernel
/-- Cell 7 at j = 563: u = 35 + 563*256 = 144163, B = 83037970, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 83037970 = 1 ∧ iter 139 747341729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83037970 ↔ P 747341729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 28056962. -/
theorem cell7_meet : iter 19 83037970 = iter 19 747341729 := by
  decide +kernel
/-- Cell 8 at j = 563: u = 419 + 563*512 = 288675, B = 166276882, arrivals 129/124. -/
theorem cell8_arrivals :
    iter 129 166276882 = 1 ∧ iter 124 1496491937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166276882 ↔ P 1496491937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 166276882 ≠ iter k 1496491937 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 563: u = 675 + 563*1024 = 577187, B = 332459794, arrivals 92/157. -/
theorem cell9_arrivals :
    iter 92 332459794 = 1 ∧ iter 157 2992138145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332459794 ↔ P 2992138145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 332459794 ≠ iter k 2992138145 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 563: u = 163 + 563*2048 = 1153187, B = 664235794, arrivals 215/142. -/
theorem cell10_arrivals :
    iter 215 664235794 = 1 ∧ iter 142 5978122145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664235794 ↔ P 5978122145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 664235794 ≠ iter k 5978122145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 563: u = 1187 + 563*4096 = 2307235, B = 1328967442, arrivals 86/216. -/
theorem cell11_arrivals :
    iter 86 1328967442 = 1 ∧ iter 216 11960706977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1328967442 ↔ P 11960706977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 215, value 2. -/
theorem cell11_meet : iter 215 1328967442 = iter 215 11960706977 := by
  decide +kernel
/-- Cell 12 at j = 563: u = 7331 + 563*8192 = 4619427, B = 2660790034, arrivals 95/144. -/
theorem cell12_arrivals :
    iter 95 2660790034 = 1 ∧ iter 144 23947110305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2660790034 ↔ P 23947110305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2660790034 ≠ iter k 23947110305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 563: u = 3235 + 563*16384 = 9227427, B = 5314998034, arrivals 126/218. -/
theorem cell13_arrivals :
    iter 126 5314998034 = 1 ∧ iter 218 47834982305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5314998034 ↔ P 47834982305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 217, value 2. -/
theorem cell13_meet : iter 217 5314998034 = iter 217 47834982305 := by
  decide +kernel
/-- Cell 14 at j = 563: u = 11427 + 563*32768 = 18459811, B = 10632851218, arrivals 146/181. -/
theorem cell14_arrivals :
    iter 146 10632851218 = 1 ∧ iter 181 95695660961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10632851218 ↔ P 95695660961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10632851218 ≠ iter k 95695660961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 563: u = 27811 + 563*131072 = 73821347, B = 42521095954, arrivals 221/132. -/
theorem cell16_arrivals :
    iter 221 42521095954 = 1 ∧ iter 132 382689863585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42521095954 ↔ P 382689863585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 42521095954 ≠ iter k 382689863585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 563: u = 224419 + 563*262144 = 147811491, B = 85139418898, arrivals 222/222. -/
theorem cell17_arrivals :
    iter 222 85139418898 = 1 ∧ iter 222 766254770081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85139418898 ↔ P 766254770081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 87, value 541829. -/
theorem cell17_meet : iter 87 85139418898 = iter 87 766254770081 := by
  decide +kernel
/-- Cell 18 at j = 563: u = 93347 + 563*524288 = 295267491, B = 170074074898, arrivals 177/134. -/
theorem cell18_arrivals :
    iter 177 170074074898 = 1 ∧ iter 134 1530666674081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170074074898 ↔ P 1530666674081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 170074074898 ≠ iter k 1530666674081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 563: u = 409824419 + 563*452984832 = 255440284835, B = 147133604065042, arrivals 266/266. -/
theorem cell28_arrivals :
    iter 266 147133604065042 = 1 ∧ iter 266 1324202436585377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147133604065042 ↔ P 1324202436585377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 141, value 14681. -/
theorem cell28_meet : iter 141 147133604065042 = iter 141 1324202436585377 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 563: [0, 3, 5, 8, 9, 10, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 648658 ≠ iter k 5837921 ∧
    iter k 5195026 ≠ iter k 46755233 ∧
    iter k 20756242 ≠ iter k 186806177 ∧
    iter k 166276882 ≠ iter k 1496491937 ∧
    iter k 332459794 ≠ iter k 2992138145 ∧
    iter k 664235794 ≠ iter k 5978122145 ∧
    iter k 2660790034 ≠ iter k 23947110305 ∧
    iter k 10632851218 ≠ iter k 95695660961 ∧
    iter k 42521095954 ≠ iter k 382689863585 ∧
    iter k 170074074898 ≠ iter k 1530666674081 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ563

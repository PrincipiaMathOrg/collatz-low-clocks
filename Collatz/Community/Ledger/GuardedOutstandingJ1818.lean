set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1818.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1818, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1818 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1818.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1818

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










/-- Cell 0 at j = 1818: u = 0 + 1818*2 = 3636, B = 2094418, arrivals 91/91. -/
theorem cell0_arrivals :
    iter 91 2094418 = 1 ∧ iter 91 18849761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2094418 ↔ P 18849761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 76, value 38. -/
theorem cell0_meet : iter 76 2094418 = iter 76 18849761 := by
  decide +kernel
/-- Cell 1 at j = 1818: u = 1 + 1818*4 = 7273, B = 4189330, arrivals 111/57. -/
theorem cell1_arrivals :
    iter 111 4189330 = 1 ∧ iter 57 37703969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4189330 ↔ P 37703969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 110, value 2. -/
theorem cell1_meet : iter 110 4189330 = iter 110 37703969 := by
  decide +kernel
/-- Cell 2 at j = 1818: u = 7 + 1818*8 = 14551, B = 8381458, arrivals 58/123. -/
theorem cell2_arrivals :
    iter 58 8381458 = 1 ∧ iter 123 75433121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8381458 ↔ P 75433121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8381458 ≠ iter k 75433121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1818: u = 11 + 1818*16 = 29099, B = 16761106, arrivals 170/94. -/
theorem cell3_arrivals :
    iter 170 16761106 = 1 ∧ iter 94 150849953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16761106 ↔ P 150849953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 169, value 2. -/
theorem cell3_meet : iter 169 16761106 = iter 169 150849953 := by
  decide +kernel
/-- Cell 4 at j = 1818: u = 19 + 1818*32 = 58195, B = 33520402, arrivals 95/95. -/
theorem cell4_arrivals :
    iter 95 33520402 = 1 ∧ iter 95 301683617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33520402 ↔ P 301683617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 80, value 38. -/
theorem cell4_meet : iter 80 33520402 = iter 80 301683617 := by
  decide +kernel
/-- Cell 5 at j = 1818: u = 3 + 1818*64 = 116355, B = 67020562, arrivals 96/123. -/
theorem cell5_arrivals :
    iter 96 67020562 = 1 ∧ iter 123 603185057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67020562 ↔ P 603185057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67020562 ≠ iter k 603185057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1818: u = 99 + 1818*128 = 232803, B = 134094610, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 134094610 = 1 ∧ iter 124 1206851489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134094610 ↔ P 1206851489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 425243. -/
theorem cell6_meet : iter 40 134094610 = iter 40 1206851489 := by
  decide +kernel
/-- Cell 7 at j = 1818: u = 35 + 1818*256 = 465443, B = 268095250, arrivals 125/98. -/
theorem cell7_arrivals :
    iter 125 268095250 = 1 ∧ iter 98 2412857249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268095250 ↔ P 2412857249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 268095250 ≠ iter k 2412857249 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1818: u = 419 + 1818*512 = 931235, B = 536391442, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 536391442 = 1 ∧ iter 126 4827522977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536391442 ↔ P 4827522977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 688132442. -/
theorem cell8_meet : iter 25 536391442 = iter 25 4827522977 := by
  decide +kernel
/-- Cell 9 at j = 1818: u = 675 + 1818*1024 = 1862307, B = 1072688914, arrivals 268/165. -/
theorem cell9_arrivals :
    iter 268 1072688914 = 1 ∧ iter 165 9654200225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072688914 ↔ P 9654200225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1072688914 ≠ iter k 9654200225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1818: u = 163 + 1818*2048 = 3723427, B = 2144694034, arrivals 101/166. -/
theorem cell10_arrivals :
    iter 101 2144694034 = 1 ∧ iter 166 19302246305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2144694034 ↔ P 19302246305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2144694034 ≠ iter k 19302246305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1818: u = 1187 + 1818*4096 = 7447715, B = 4289883922, arrivals 105/105. -/
theorem cell11_arrivals :
    iter 105 4289883922 = 1 ∧ iter 105 38608955297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4289883922 ↔ P 38608955297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 82, value 32357. -/
theorem cell11_meet : iter 82 4289883922 = iter 82 38608955297 := by
  decide +kernel
/-- Cell 12 at j = 1818: u = 7331 + 1818*8192 = 14900387, B = 8582622994, arrivals 130/130. -/
theorem cell12_arrivals :
    iter 130 8582622994 = 1 ∧ iter 130 77243606945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8582622994 ↔ P 77243606945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 86, value 36416. -/
theorem cell12_meet : iter 86 8582622994 = iter 86 77243606945 := by
  decide +kernel
/-- Cell 13 at j = 1818: u = 3235 + 1818*16384 = 29789347, B = 17158663954, arrivals 169/180. -/
theorem cell13_arrivals :
    iter 169 17158663954 = 1 ∧ iter 180 154427975585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17158663954 ↔ P 154427975585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17158663954 ≠ iter k 154427975585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1818: u = 11427 + 1818*32768 = 59583651, B = 34320183058, arrivals 108/108. -/
theorem cell14_arrivals :
    iter 108 34320183058 = 1 ∧ iter 108 308881647521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34320183058 ↔ P 308881647521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 206619437. -/
theorem cell14_meet : iter 47 34320183058 = iter 47 308881647521 := by
  decide +kernel
/-- Cell 16 at j = 1818: u = 27811 + 1818*131072 = 238316707, B = 137270423314, arrivals 107/110. -/
theorem cell16_arrivals :
    iter 107 137270423314 = 1 ∧ iter 110 1235433809825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137270423314 ↔ P 1235433809825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 137270423314 ≠ iter k 1235433809825 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1818: u = 224419 + 1818*262144 = 476802211, B = 274638073618, arrivals 211/211. -/
theorem cell17_arrivals :
    iter 211 274638073618 = 1 ∧ iter 211 2471742662561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274638073618 ↔ P 2471742662561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 120, value 974. -/
theorem cell17_meet : iter 120 274638073618 = iter 120 2471742662561 := by
  decide +kernel
/-- Cell 18 at j = 1818: u = 93347 + 1818*524288 = 953248931, B = 549071384338, arrivals 174/174. -/
theorem cell18_arrivals :
    iter 174 549071384338 = 1 ∧ iter 174 4941642459041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549071384338 ↔ P 4941642459041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 87, value 388253. -/
theorem cell18_meet : iter 87 549071384338 = iter 87 4941642459041 := by
  decide +kernel
/-- Cell 28 at j = 1818: u = 409824419 + 1818*452984832 = 823936248995, B = 474587279421202, arrivals 217/301. -/
theorem cell28_arrivals :
    iter 217 474587279421202 = 1 ∧ iter 301 4271285514790817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474587279421202 ↔ P 4271285514790817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 300, value 2. -/
theorem cell28_meet : iter 300 474587279421202 = iter 300 4271285514790817 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1818: [2, 5, 7, 9, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8381458 ≠ iter k 75433121 ∧
    iter k 67020562 ≠ iter k 603185057 ∧
    iter k 268095250 ≠ iter k 2412857249 ∧
    iter k 1072688914 ≠ iter k 9654200225 ∧
    iter k 2144694034 ≠ iter k 19302246305 ∧
    iter k 17158663954 ≠ iter k 154427975585 ∧
    iter k 137270423314 ≠ iter k 1235433809825 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1818

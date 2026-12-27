set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1934.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1934, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1934 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1934.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1934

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










/-- Cell 0 at j = 1934: u = 0 + 1934*2 = 3868, B = 2228050, arrivals 64/145. -/
theorem cell0_arrivals :
    iter 64 2228050 = 1 ∧ iter 145 20052449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2228050 ↔ P 20052449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2228050 ≠ iter k 20052449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1934: u = 1 + 1934*4 = 7737, B = 4456594, arrivals 146/62. -/
theorem cell1_arrivals :
    iter 146 4456594 = 1 ∧ iter 62 40109345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4456594 ↔ P 40109345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4456594 = iter 145 40109345 := by
  decide +kernel
/-- Cell 2 at j = 1934: u = 7 + 1934*8 = 15479, B = 8915986, arrivals 128/128. -/
theorem cell2_arrivals :
    iter 128 8915986 = 1 ∧ iter 128 80243873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8915986 ↔ P 80243873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 692. -/
theorem cell2_meet : iter 104 8915986 = iter 104 80243873 := by
  decide +kernel
/-- Cell 3 at j = 1934: u = 11 + 1934*16 = 30955, B = 17830162, arrivals 102/167. -/
theorem cell3_arrivals :
    iter 102 17830162 = 1 ∧ iter 167 160471457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17830162 ↔ P 160471457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17830162 ≠ iter k 160471457 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1934: u = 19 + 1934*32 = 61907, B = 35658514, arrivals 130/130. -/
theorem cell4_arrivals :
    iter 130 35658514 = 1 ∧ iter 130 320926625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35658514 ↔ P 320926625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 692. -/
theorem cell4_meet : iter 106 35658514 = iter 106 320926625 := by
  decide +kernel
/-- Cell 5 at j = 1934: u = 3 + 1934*64 = 123779, B = 71296786, arrivals 150/85. -/
theorem cell5_arrivals :
    iter 150 71296786 = 1 ∧ iter 85 641671073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71296786 ↔ P 641671073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 71296786 ≠ iter k 641671073 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1934: u = 99 + 1934*128 = 247651, B = 142647058, arrivals 170/170. -/
theorem cell6_arrivals :
    iter 170 142647058 = 1 ∧ iter 170 1283823521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142647058 ↔ P 1283823521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 148, value 533. -/
theorem cell6_meet : iter 148 142647058 = iter 148 1283823521 := by
  decide +kernel
/-- Cell 7 at j = 1934: u = 35 + 1934*256 = 495139, B = 285200146, arrivals 68/106. -/
theorem cell7_arrivals :
    iter 68 285200146 = 1 ∧ iter 106 2566801313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285200146 ↔ P 2566801313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 105, value 2. -/
theorem cell7_meet : iter 105 285200146 = iter 105 2566801313 := by
  decide +kernel
/-- Cell 8 at j = 1934: u = 419 + 1934*512 = 990627, B = 570601234, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 570601234 = 1 ∧ iter 126 5135411105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570601234 ↔ P 5135411105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 64265123. -/
theorem cell8_meet : iter 19 570601234 = iter 19 5135411105 := by
  decide +kernel
/-- Cell 9 at j = 1934: u = 675 + 1934*1024 = 1981091, B = 1141108498, arrivals 108/89. -/
theorem cell9_arrivals :
    iter 108 1141108498 = 1 ∧ iter 89 10269976481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141108498 ↔ P 10269976481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1141108498 ≠ iter k 10269976481 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1934: u = 163 + 1934*2048 = 3960995, B = 2281533202, arrivals 155/155. -/
theorem cell10_arrivals :
    iter 155 2281533202 = 1 ∧ iter 155 20533798817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2281533202 ↔ P 20533798817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 59, value 271628. -/
theorem cell10_meet : iter 59 2281533202 = iter 59 20533798817 := by
  decide +kernel
/-- Cell 11 at j = 1934: u = 1187 + 1934*4096 = 7922851, B = 4563562258, arrivals 156/110. -/
theorem cell11_arrivals :
    iter 156 4563562258 = 1 ∧ iter 110 41072060321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4563562258 ↔ P 41072060321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 4563562258 = iter 155 41072060321 := by
  decide +kernel
/-- Cell 12 at j = 1934: u = 7331 + 1934*8192 = 15850659, B = 9129979666, arrivals 138/149. -/
theorem cell12_arrivals :
    iter 138 9129979666 = 1 ∧ iter 149 82169816993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9129979666 ↔ P 82169816993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9129979666 ≠ iter k 82169816993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1934: u = 3235 + 1934*16384 = 31689891, B = 18253377298, arrivals 158/204. -/
theorem cell13_arrivals :
    iter 158 18253377298 = 1 ∧ iter 204 164280395681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18253377298 ↔ P 164280395681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 203, value 2. -/
theorem cell13_meet : iter 203 18253377298 = iter 203 164280395681 := by
  decide +kernel
/-- Cell 14 at j = 1934: u = 11427 + 1934*32768 = 63384739, B = 36509609746, arrivals 94/140. -/
theorem cell14_arrivals :
    iter 94 36509609746 = 1 ∧ iter 140 328586487713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36509609746 ↔ P 328586487713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 2. -/
theorem cell14_meet : iter 139 36509609746 = iter 139 328586487713 := by
  decide +kernel
/-- Cell 16 at j = 1934: u = 27811 + 1934*131072 = 253521059, B = 146028130066, arrivals 207/218. -/
theorem cell16_arrivals :
    iter 207 146028130066 = 1 ∧ iter 218 1314253170593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146028130066 ↔ P 1314253170593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 146028130066 ≠ iter k 1314253170593 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1934: u = 224419 + 1934*262144 = 507210915, B = 292153487122, arrivals 135/257. -/
theorem cell17_arrivals :
    iter 135 292153487122 = 1 ∧ iter 257 2629381384097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292153487122 ↔ P 2629381384097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 256, value 2. -/
theorem cell17_meet : iter 256 292153487122 = iter 256 2629381384097 := by
  decide +kernel
/-- Cell 18 at j = 1934: u = 93347 + 1934*524288 = 1014066339, B = 584102211346, arrivals 136/182. -/
theorem cell18_arrivals :
    iter 136 584102211346 = 1 ∧ iter 182 5256919902113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584102211346 ↔ P 5256919902113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 181, value 2. -/
theorem cell18_meet : iter 181 584102211346 = iter 181 5256919902113 := by
  decide +kernel
/-- Cell 28 at j = 1934: u = 409824419 + 1934*452984832 = 876482489507, B = 504853913956114, arrivals 187/187. -/
theorem cell28_arrivals :
    iter 187 504853913956114 = 1 ∧ iter 187 4543685225605025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504853913956114 ↔ P 4543685225605025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 101427600584. -/
theorem cell28_meet : iter 63 504853913956114 = iter 63 4543685225605025 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1934: [0, 3, 5, 9, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2228050 ≠ iter k 20052449 ∧
    iter k 17830162 ≠ iter k 160471457 ∧
    iter k 71296786 ≠ iter k 641671073 ∧
    iter k 1141108498 ≠ iter k 10269976481 ∧
    iter k 9129979666 ≠ iter k 82169816993 ∧
    iter k 146028130066 ≠ iter k 1314253170593 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1934

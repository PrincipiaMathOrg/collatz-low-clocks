set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2164.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2164, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2164 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2164.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2164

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










/-- Cell 0 at j = 2164: u = 0 + 2164*2 = 4328, B = 2493010, arrivals 123/123. -/
theorem cell0_arrivals :
    iter 123 2493010 = 1 ∧ iter 123 22437089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2493010 ↔ P 22437089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 236909. -/
theorem cell0_meet : iter 24 2493010 = iter 24 22437089 := by
  decide +kernel
/-- Cell 1 at j = 2164: u = 1 + 2164*4 = 8657, B = 4986514, arrivals 116/78. -/
theorem cell1_arrivals :
    iter 116 4986514 = 1 ∧ iter 78 44878625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4986514 ↔ P 44878625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 4986514 = iter 115 44878625 := by
  decide +kernel
/-- Cell 2 at j = 2164: u = 7 + 2164*8 = 17319, B = 9975826, arrivals 117/174. -/
theorem cell2_arrivals :
    iter 117 9975826 = 1 ∧ iter 174 89782433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9975826 ↔ P 89782433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9975826 ≠ iter k 89782433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2164: u = 11 + 2164*16 = 34635, B = 19949842, arrivals 175/178. -/
theorem cell3_arrivals :
    iter 175 19949842 = 1 ∧ iter 178 179548577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19949842 ↔ P 179548577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19949842 ≠ iter k 179548577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2164: u = 19 + 2164*32 = 69267, B = 39897874, arrivals 157/157. -/
theorem cell4_arrivals :
    iter 157 39897874 = 1 ∧ iter 157 359080865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39897874 ↔ P 359080865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 399881. -/
theorem cell4_meet : iter 32 39897874 = iter 32 359080865 := by
  decide +kernel
/-- Cell 5 at j = 2164: u = 3 + 2164*64 = 138499, B = 79775506, arrivals 112/166. -/
theorem cell5_arrivals :
    iter 112 79775506 = 1 ∧ iter 166 717979553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79775506 ↔ P 717979553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 79775506 = iter 165 717979553 := by
  decide +kernel
/-- Cell 6 at j = 2164: u = 99 + 2164*128 = 277091, B = 159604498, arrivals 167/181. -/
theorem cell6_arrivals :
    iter 167 159604498 = 1 ∧ iter 181 1436440481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159604498 ↔ P 1436440481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 180, value 2. -/
theorem cell6_meet : iter 180 159604498 = iter 180 1436440481 := by
  decide +kernel
/-- Cell 7 at j = 2164: u = 35 + 2164*256 = 554019, B = 319115026, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 319115026 = 1 ∧ iter 122 2872035233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319115026 ↔ P 2872035233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31947536. -/
theorem cell7_meet : iter 16 319115026 = iter 16 2872035233 := by
  decide +kernel
/-- Cell 8 at j = 2164: u = 419 + 2164*512 = 1108387, B = 638430994, arrivals 161/123. -/
theorem cell8_arrivals :
    iter 161 638430994 = 1 ∧ iter 123 5745878945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638430994 ↔ P 5745878945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 160, value 2. -/
theorem cell8_meet : iter 160 638430994 = iter 160 5745878945 := by
  decide +kernel
/-- Cell 9 at j = 2164: u = 675 + 2164*1024 = 2216611, B = 1276768018, arrivals 181/181. -/
theorem cell9_arrivals :
    iter 181 1276768018 = 1 ∧ iter 181 11490912161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1276768018 ↔ P 11490912161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 30746351. -/
theorem cell9_meet : iter 45 1276768018 = iter 45 11490912161 := by
  decide +kernel
/-- Cell 10 at j = 2164: u = 163 + 2164*2048 = 4432035, B = 2552852242, arrivals 182/117. -/
theorem cell10_arrivals :
    iter 182 2552852242 = 1 ∧ iter 117 22975670177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2552852242 ↔ P 22975670177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2552852242 ≠ iter k 22975670177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2164: u = 1187 + 2164*4096 = 8864931, B = 5106200338, arrivals 164/164. -/
theorem cell11_arrivals :
    iter 164 5106200338 = 1 ∧ iter 164 45955803041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5106200338 ↔ P 45955803041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 53915267. -/
theorem cell11_meet : iter 24 5106200338 = iter 24 45955803041 := by
  decide +kernel
/-- Cell 12 at j = 2164: u = 7331 + 2164*8192 = 17734819, B = 10215255826, arrivals 103/184. -/
theorem cell12_arrivals :
    iter 103 10215255826 = 1 ∧ iter 184 91937302433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10215255826 ↔ P 91937302433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10215255826 ≠ iter k 91937302433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2164: u = 3235 + 2164*16384 = 35458211, B = 20423929618, arrivals 185/136. -/
theorem cell13_arrivals :
    iter 185 20423929618 = 1 ∧ iter 136 183815366561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20423929618 ↔ P 183815366561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20423929618 ≠ iter k 183815366561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2164: u = 11427 + 2164*32768 = 70921379, B = 40850714386, arrivals 137/137. -/
theorem cell14_arrivals :
    iter 137 40850714386 = 1 ∧ iter 137 367656429473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40850714386 ↔ P 367656429473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 43182092. -/
theorem cell14_meet : iter 40 40850714386 = iter 40 367656429473 := by
  decide +kernel
/-- Cell 16 at j = 2164: u = 27811 + 2164*131072 = 283667619, B = 163392548626, arrivals 177/177. -/
theorem cell16_arrivals :
    iter 177 163392548626 = 1 ∧ iter 177 1470532937633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163392548626 ↔ P 1470532937633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 518152403. -/
theorem cell16_meet : iter 40 163392548626 = iter 40 1470532937633 := by
  decide +kernel
/-- Cell 17 at j = 2164: u = 224419 + 2164*262144 = 567504035, B = 326882324242, arrivals 192/330. -/
theorem cell17_arrivals :
    iter 192 326882324242 = 1 ∧ iter 330 2941940918177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326882324242 ↔ P 2941940918177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 329, value 2. -/
theorem cell17_meet : iter 329 326882324242 = iter 329 2941940918177 := by
  decide +kernel
/-- Cell 18 at j = 2164: u = 93347 + 2164*524288 = 1134652579, B = 653559885586, arrivals 244/244. -/
theorem cell18_arrivals :
    iter 244 653559885586 = 1 ∧ iter 244 5882038970273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653559885586 ↔ P 5882038970273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 69, value 18464537. -/
theorem cell18_meet : iter 69 653559885586 = iter 69 5882038970273 := by
  decide +kernel
/-- Cell 28 at j = 2164: u = 409824419 + 2164*452984832 = 980669000867, B = 564865344499474, arrivals 184/287. -/
theorem cell28_arrivals :
    iter 184 564865344499474 = 1 ∧ iter 287 5083788100495265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564865344499474 ↔ P 5083788100495265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 564865344499474 ≠ iter k 5083788100495265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2164: [2, 3, 10, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9975826 ≠ iter k 89782433 ∧
    iter k 19949842 ≠ iter k 179548577 ∧
    iter k 2552852242 ≠ iter k 22975670177 ∧
    iter k 10215255826 ≠ iter k 91937302433 ∧
    iter k 20423929618 ≠ iter k 183815366561 ∧
    iter k 564865344499474 ≠ iter k 5083788100495265 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2164

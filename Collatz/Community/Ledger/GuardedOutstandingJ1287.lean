set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1287.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1287, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1287 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1287.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1287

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










/-- Cell 0 at j = 1287: u = 0 + 1287*2 = 2574, B = 1482706, arrivals 62/127. -/
theorem cell0_arrivals :
    iter 62 1482706 = 1 ∧ iter 127 13344353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1482706 ↔ P 13344353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1482706 ≠ iter k 13344353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1287: u = 1 + 1287*4 = 5149, B = 2965906, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 2965906 = 1 ∧ iter 112 26693153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2965906 ↔ P 26693153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 83, value 911. -/
theorem cell1_meet : iter 83 2965906 = iter 83 26693153 := by
  decide +kernel
/-- Cell 2 at j = 1287: u = 7 + 1287*8 = 10303, B = 5934610, arrivals 197/83. -/
theorem cell2_arrivals :
    iter 197 5934610 = 1 ∧ iter 83 53411489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5934610 ↔ P 53411489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 5934610 = iter 196 53411489 := by
  decide +kernel
/-- Cell 3 at j = 1287: u = 11 + 1287*16 = 20603, B = 11867410, arrivals 141/98. -/
theorem cell3_arrivals :
    iter 141 11867410 = 1 ∧ iter 98 106806689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11867410 ↔ P 106806689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11867410 ≠ iter k 106806689 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1287: u = 19 + 1287*32 = 41203, B = 23733010, arrivals 99/99. -/
theorem cell4_arrivals :
    iter 99 23733010 = 1 ∧ iter 99 213597089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23733010 ↔ P 213597089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 45, value 1714574. -/
theorem cell4_meet : iter 45 23733010 = iter 45 213597089 := by
  decide +kernel
/-- Cell 5 at j = 1287: u = 3 + 1287*64 = 82371, B = 47445778, arrivals 132/100. -/
theorem cell5_arrivals :
    iter 132 47445778 = 1 ∧ iter 100 427012001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47445778 ↔ P 427012001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 47445778 = iter 131 427012001 := by
  decide +kernel
/-- Cell 6 at j = 1287: u = 99 + 1287*128 = 164835, B = 94945042, arrivals 171/171. -/
theorem cell6_arrivals :
    iter 171 94945042 = 1 ∧ iter 171 854505377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94945042 ↔ P 854505377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 6015026. -/
theorem cell6_meet : iter 23 94945042 = iter 23 854505377 := by
  decide +kernel
/-- Cell 7 at j = 1287: u = 35 + 1287*256 = 329507, B = 189796114, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 189796114 = 1 ∧ iter 102 1708165025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189796114 ↔ P 1708165025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 9018074. -/
theorem cell7_meet : iter 25 189796114 = iter 25 1708165025 := by
  decide +kernel
/-- Cell 8 at j = 1287: u = 419 + 1287*512 = 659363, B = 379793170, arrivals 73/119. -/
theorem cell8_arrivals :
    iter 73 379793170 = 1 ∧ iter 119 3418138529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379793170 ↔ P 3418138529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 118, value 2. -/
theorem cell8_meet : iter 118 379793170 = iter 118 3418138529 := by
  decide +kernel
/-- Cell 9 at j = 1287: u = 675 + 1287*1024 = 1318563, B = 759492370, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 759492370 = 1 ∧ iter 120 6835431329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759492370 ↔ P 6835431329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 3007244. -/
theorem cell9_meet : iter 27 759492370 = iter 27 6835431329 := by
  decide +kernel
/-- Cell 10 at j = 1287: u = 163 + 1287*2048 = 2635939, B = 1518300946, arrivals 137/105. -/
theorem cell10_arrivals :
    iter 137 1518300946 = 1 ∧ iter 105 13664708513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1518300946 ↔ P 13664708513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 136, value 2. -/
theorem cell10_meet : iter 136 1518300946 = iter 136 13664708513 := by
  decide +kernel
/-- Cell 11 at j = 1287: u = 1187 + 1287*4096 = 5272739, B = 3037097746, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 3037097746 = 1 ∧ iter 195 27333879713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3037097746 ↔ P 27333879713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 30439604. -/
theorem cell11_meet : iter 32 3037097746 = iter 32 27333879713 := by
  decide +kernel
/-- Cell 12 at j = 1287: u = 7331 + 1287*8192 = 10550435, B = 6077050642, arrivals 204/161. -/
theorem cell12_arrivals :
    iter 204 6077050642 = 1 ∧ iter 161 54693455777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6077050642 ↔ P 54693455777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6077050642 ≠ iter k 54693455777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1287: u = 3235 + 1287*16384 = 21089443, B = 12147519250, arrivals 108/178. -/
theorem cell13_arrivals :
    iter 108 12147519250 = 1 ∧ iter 178 109327673249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12147519250 ↔ P 109327673249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 12147519250 = iter 177 109327673249 := by
  decide +kernel
/-- Cell 14 at j = 1287: u = 11427 + 1287*32768 = 42183843, B = 24297893650, arrivals 198/236. -/
theorem cell14_arrivals :
    iter 198 24297893650 = 1 ∧ iter 236 218681042849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24297893650 ↔ P 218681042849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 24297893650 = iter 235 218681042849 := by
  decide +kernel
/-- Cell 16 at j = 1287: u = 27811 + 1287*131072 = 168717475, B = 97181265682, arrivals 111/219. -/
theorem cell16_arrivals :
    iter 111 97181265682 = 1 ∧ iter 219 874631391137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97181265682 ↔ P 874631391137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 97181265682 = iter 218 874631391137 := by
  decide +kernel
/-- Cell 17 at j = 1287: u = 224419 + 1287*262144 = 337603747, B = 194459758354, arrivals 128/182. -/
theorem cell17_arrivals :
    iter 128 194459758354 = 1 ∧ iter 182 1750137825185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194459758354 ↔ P 1750137825185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 194459758354 = iter 181 1750137825185 := by
  decide +kernel
/-- Cell 18 at j = 1287: u = 93347 + 1287*524288 = 674852003, B = 388714753810, arrivals 99/183. -/
theorem cell18_arrivals :
    iter 99 388714753810 = 1 ∧ iter 183 3498432784289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388714753810 ↔ P 3498432784289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 388714753810 = iter 182 3498432784289 := by
  decide +kernel
/-- Cell 28 at j = 1287: u = 409824419 + 1287*452984832 = 583401303203, B = 336039150645010, arrivals 207/383. -/
theorem cell28_arrivals :
    iter 207 336039150645010 = 1 ∧ iter 383 3024352355805089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336039150645010 ↔ P 3024352355805089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 382, value 2. -/
theorem cell28_meet : iter 382 336039150645010 = iter 382 3024352355805089 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1287: [0, 3, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1482706 ≠ iter k 13344353 ∧
    iter k 11867410 ≠ iter k 106806689 ∧
    iter k 6077050642 ≠ iter k 54693455777 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1287

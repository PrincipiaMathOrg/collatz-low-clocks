set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 906.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 906, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 906 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 906.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ906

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










/-- Cell 0 at j = 906: u = 0 + 906*2 = 1812, B = 1043794, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 1043794 = 1 ∧ iter 117 9394145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043794 ↔ P 9394145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 70616. -/
theorem cell0_meet : iter 34 1043794 = iter 34 9394145 := by
  decide +kernel
/-- Cell 1 at j = 906: u = 1 + 906*4 = 3625, B = 2088082, arrivals 56/148. -/
theorem cell1_arrivals :
    iter 56 2088082 = 1 ∧ iter 148 18792737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2088082 ↔ P 18792737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 2088082 = iter 147 18792737 := by
  decide +kernel
/-- Cell 2 at j = 906: u = 7 + 906*8 = 7255, B = 4178962, arrivals 149/92. -/
theorem cell2_arrivals :
    iter 149 4178962 = 1 ∧ iter 92 37610657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4178962 ↔ P 37610657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4178962 ≠ iter k 37610657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 906: u = 11 + 906*16 = 14507, B = 8356114, arrivals 93/150. -/
theorem cell3_arrivals :
    iter 93 8356114 = 1 ∧ iter 150 75205025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8356114 ↔ P 75205025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8356114 ≠ iter k 75205025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 906: u = 19 + 906*32 = 29011, B = 16710418, arrivals 94/124. -/
theorem cell4_arrivals :
    iter 94 16710418 = 1 ∧ iter 124 150393761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16710418 ↔ P 150393761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 16710418 = iter 123 150393761 := by
  decide +kernel
/-- Cell 5 at j = 906: u = 3 + 906*64 = 57987, B = 33400594, arrivals 152/133. -/
theorem cell5_arrivals :
    iter 152 33400594 = 1 ∧ iter 133 300605345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33400594 ↔ P 300605345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 33400594 ≠ iter k 300605345 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 906: u = 99 + 906*128 = 116067, B = 66854674, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 66854674 = 1 ∧ iter 107 601692065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66854674 ↔ P 601692065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 502544. -/
theorem cell6_meet : iter 34 66854674 = iter 34 601692065 := by
  decide +kernel
/-- Cell 7 at j = 906: u = 35 + 906*256 = 231971, B = 133615378, arrivals 116/154. -/
theorem cell7_arrivals :
    iter 116 133615378 = 1 ∧ iter 154 1202538401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133615378 ↔ P 1202538401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 133615378 = iter 153 1202538401 := by
  decide +kernel
/-- Cell 8 at j = 906: u = 419 + 906*512 = 464291, B = 267431698, arrivals 220/128. -/
theorem cell8_arrivals :
    iter 220 267431698 = 1 ∧ iter 128 2406885281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267431698 ↔ P 2406885281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 219, value 2. -/
theorem cell8_meet : iter 219 267431698 = iter 219 2406885281 := by
  decide +kernel
/-- Cell 9 at j = 906: u = 675 + 906*1024 = 928419, B = 534769426, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 534769426 = 1 ∧ iter 129 4812924833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534769426 ↔ P 4812924833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 4019834. -/
theorem cell9_meet : iter 34 534769426 = iter 34 4812924833 := by
  decide +kernel
/-- Cell 10 at j = 906: u = 163 + 906*2048 = 1855651, B = 1068855058, arrivals 127/203. -/
theorem cell10_arrivals :
    iter 127 1068855058 = 1 ∧ iter 203 9619695521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068855058 ↔ P 9619695521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 1068855058 = iter 202 9619695521 := by
  decide +kernel
/-- Cell 11 at j = 906: u = 1187 + 906*4096 = 3712163, B = 2138205970, arrivals 101/128. -/
theorem cell11_arrivals :
    iter 101 2138205970 = 1 ∧ iter 128 19243853729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2138205970 ↔ P 19243853729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2138205970 ≠ iter k 19243853729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 906: u = 7331 + 906*8192 = 7429283, B = 4279267090, arrivals 102/205. -/
theorem cell12_arrivals :
    iter 102 4279267090 = 1 ∧ iter 205 38513403809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4279267090 ↔ P 38513403809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4279267090 ≠ iter k 38513403809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 906: u = 3235 + 906*16384 = 14847139, B = 8551952146, arrivals 206/206. -/
theorem cell13_arrivals :
    iter 206 8551952146 = 1 ∧ iter 206 76967569313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8551952146 ↔ P 76967569313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 94, value 310007. -/
theorem cell13_meet : iter 94 8551952146 = iter 94 76967569313 := by
  decide +kernel
/-- Cell 14 at j = 906: u = 11427 + 906*32768 = 29699235, B = 17106759442, arrivals 150/150. -/
theorem cell14_arrivals :
    iter 150 17106759442 = 1 ∧ iter 150 153960834977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17106759442 ↔ P 153960834977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 99, value 19379. -/
theorem cell14_meet : iter 99 17106759442 = iter 99 153960834977 := by
  decide +kernel
/-- Cell 16 at j = 906: u = 27811 + 906*131072 = 118779043, B = 68416728850, arrivals 209/247. -/
theorem cell16_arrivals :
    iter 209 68416728850 = 1 ∧ iter 247 615750559649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68416728850 ↔ P 615750559649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 246, value 2. -/
theorem cell16_meet : iter 246 68416728850 = iter 246 615750559649 := by
  decide +kernel
/-- Cell 17 at j = 906: u = 224419 + 906*262144 = 237726883, B = 136930684690, arrivals 137/191. -/
theorem cell17_arrivals :
    iter 137 136930684690 = 1 ∧ iter 191 1232376162209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136930684690 ↔ P 1232376162209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 136930684690 = iter 190 1232376162209 := by
  decide +kernel
/-- Cell 18 at j = 906: u = 93347 + 906*524288 = 475098275, B = 273656606482, arrivals 211/211. -/
theorem cell18_arrivals :
    iter 211 273656606482 = 1 ∧ iter 211 2462909458337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273656606482 ↔ P 2462909458337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 108, value 16346. -/
theorem cell18_meet : iter 108 273656606482 = iter 108 2462909458337 := by
  decide +kernel
/-- Cell 28 at j = 906: u = 409824419 + 906*452984832 = 410814082211, B = 236628911353618, arrivals 178/273. -/
theorem cell28_arrivals :
    iter 178 236628911353618 = 1 ∧ iter 273 2129660202182561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236628911353618 ↔ P 2129660202182561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 236628911353618 ≠ iter k 2129660202182561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 906: [2, 3, 5, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4178962 ≠ iter k 37610657 ∧
    iter k 8356114 ≠ iter k 75205025 ∧
    iter k 33400594 ≠ iter k 300605345 ∧
    iter k 2138205970 ≠ iter k 19243853729 ∧
    iter k 4279267090 ≠ iter k 38513403809 ∧
    iter k 236628911353618 ≠ iter k 2129660202182561 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ906

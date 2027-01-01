set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2878.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2878, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2878 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2878.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2878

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










/-- Cell 0 at j = 2878: u = 0 + 2878*2 = 5756, B = 3315538, arrivals 79/63. -/
theorem cell0_arrivals :
    iter 79 3315538 = 1 ∧ iter 63 29839841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3315538 ↔ P 29839841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 78, value 2. -/
theorem cell0_meet : iter 78 3315538 = iter 78 29839841 := by
  decide +kernel
/-- Cell 1 at j = 2878: u = 1 + 2878*4 = 11513, B = 6631570, arrivals 118/80. -/
theorem cell1_arrivals :
    iter 118 6631570 = 1 ∧ iter 80 59684129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6631570 ↔ P 59684129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6631570 = iter 117 59684129 := by
  decide +kernel
/-- Cell 2 at j = 2878: u = 7 + 2878*8 = 23031, B = 13265938, arrivals 241/184. -/
theorem cell2_arrivals :
    iter 241 13265938 = 1 ∧ iter 184 119393441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13265938 ↔ P 119393441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13265938 ≠ iter k 119393441 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2878: u = 11 + 2878*16 = 46059, B = 26530066, arrivals 101/204. -/
theorem cell3_arrivals :
    iter 101 26530066 = 1 ∧ iter 204 238770593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26530066 ↔ P 238770593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26530066 ≠ iter k 238770593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2878: u = 19 + 2878*32 = 92115, B = 53058322, arrivals 140/159. -/
theorem cell4_arrivals :
    iter 140 53058322 = 1 ∧ iter 159 477524897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53058322 ↔ P 477524897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53058322 ≠ iter k 477524897 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2878: u = 3 + 2878*64 = 184195, B = 106096402, arrivals 133/141. -/
theorem cell5_arrivals :
    iter 133 106096402 = 1 ∧ iter 141 954867617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106096402 ↔ P 954867617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 106096402 = iter 140 954867617 := by
  decide +kernel
/-- Cell 6 at j = 2878: u = 99 + 2878*128 = 368483, B = 212246290, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 212246290 = 1 ∧ iter 104 1910216609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212246290 ↔ P 1910216609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 15127175. -/
theorem cell6_meet : iter 26 212246290 = iter 26 1910216609 := by
  decide +kernel
/-- Cell 7 at j = 2878: u = 35 + 2878*256 = 736803, B = 424398610, arrivals 124/284. -/
theorem cell7_arrivals :
    iter 124 424398610 = 1 ∧ iter 284 3819587489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424398610 ↔ P 3819587489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 283, value 2. -/
theorem cell7_meet : iter 283 424398610 = iter 283 3819587489 := by
  decide +kernel
/-- Cell 8 at j = 2878: u = 419 + 2878*512 = 1473955, B = 848998162, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 848998162 = 1 ∧ iter 125 7640983457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848998162 ↔ P 7640983457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 95620142. -/
theorem cell8_meet : iter 19 848998162 = iter 19 7640983457 := by
  decide +kernel
/-- Cell 9 at j = 2878: u = 675 + 2878*1024 = 2947747, B = 1697902354, arrivals 145/107. -/
theorem cell9_arrivals :
    iter 145 1697902354 = 1 ∧ iter 107 15281121185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1697902354 ↔ P 15281121185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 1697902354 = iter 144 15281121185 := by
  decide +kernel
/-- Cell 10 at j = 2878: u = 163 + 2878*2048 = 5894307, B = 3395120914, arrivals 165/173. -/
theorem cell10_arrivals :
    iter 165 3395120914 = 1 ∧ iter 173 30556088225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3395120914 ↔ P 30556088225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3395120914 = iter 172 30556088225 := by
  decide +kernel
/-- Cell 11 at j = 2878: u = 1187 + 2878*4096 = 11789475, B = 6790737682, arrivals 212/212. -/
theorem cell11_arrivals :
    iter 212 6790737682 = 1 ∧ iter 212 61116639137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6790737682 ↔ P 61116639137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 8507603. -/
theorem cell11_meet : iter 35 6790737682 = iter 35 61116639137 := by
  decide +kernel
/-- Cell 12 at j = 2878: u = 7331 + 2878*8192 = 23583907, B = 13584330514, arrivals 140/194. -/
theorem cell12_arrivals :
    iter 140 13584330514 = 1 ∧ iter 194 122258974625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13584330514 ↔ P 122258974625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 13584330514 = iter 193 122258974625 := by
  decide +kernel
/-- Cell 13 at j = 2878: u = 3235 + 2878*16384 = 47156387, B = 27162078994, arrivals 149/176. -/
theorem cell13_arrivals :
    iter 149 27162078994 = 1 ∧ iter 176 244458710945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27162078994 ↔ P 244458710945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27162078994 ≠ iter k 244458710945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2878: u = 11427 + 2878*32768 = 94317731, B = 54327013138, arrivals 131/112. -/
theorem cell14_arrivals :
    iter 131 54327013138 = 1 ∧ iter 112 488943118241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54327013138 ↔ P 488943118241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54327013138 ≠ iter k 488943118241 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2878: u = 27811 + 2878*131072 = 377253027, B = 217297743634, arrivals 198/179. -/
theorem cell16_arrivals :
    iter 198 217297743634 = 1 ∧ iter 179 1955679692705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217297743634 ↔ P 1955679692705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 217297743634 ≠ iter k 1955679692705 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2878: u = 224419 + 2878*262144 = 754674851, B = 434692714258, arrivals 145/145. -/
theorem cell17_arrivals :
    iter 145 434692714258 = 1 ∧ iter 145 3912234428321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434692714258 ↔ P 3912234428321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 120, value 1541. -/
theorem cell17_meet : iter 120 434692714258 = iter 120 3912234428321 := by
  decide +kernel
/-- Cell 18 at j = 2878: u = 93347 + 2878*524288 = 1508994211, B = 869180665618, arrivals 219/146. -/
theorem cell18_arrivals :
    iter 219 869180665618 = 1 ∧ iter 146 7822625990561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869180665618 ↔ P 7822625990561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 869180665618 ≠ iter k 7822625990561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2878: u = 409824419 + 2878*452984832 = 1304100170915, B = 751161698447122, arrivals 151/300. -/
theorem cell28_arrivals :
    iter 151 751161698447122 = 1 ∧ iter 300 6760455286024097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751161698447122 ↔ P 6760455286024097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 751161698447122 ≠ iter k 6760455286024097 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2878: [2, 3, 4, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13265938 ≠ iter k 119393441 ∧
    iter k 26530066 ≠ iter k 238770593 ∧
    iter k 53058322 ≠ iter k 477524897 ∧
    iter k 27162078994 ≠ iter k 244458710945 ∧
    iter k 54327013138 ≠ iter k 488943118241 ∧
    iter k 217297743634 ≠ iter k 1955679692705 ∧
    iter k 869180665618 ≠ iter k 7822625990561 ∧
    iter k 751161698447122 ≠ iter k 6760455286024097 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2878

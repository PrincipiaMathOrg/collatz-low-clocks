set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 134.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 134, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 134 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 134.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ134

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










/-- Cell 0 at j = 134: u = 0 + 134*2 = 268, B = 154450, arrivals 103/122. -/
theorem cell0_arrivals :
    iter 103 154450 = 1 ∧ iter 122 1390049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154450 ↔ P 1390049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 154450 ≠ iter k 1390049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 134: u = 1 + 134*4 = 537, B = 309394, arrivals 120/58. -/
theorem cell1_arrivals :
    iter 120 309394 = 1 ∧ iter 58 2784545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309394 ↔ P 2784545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 309394 = iter 119 2784545 := by
  decide +kernel
/-- Cell 2 at j = 134: u = 7 + 134*8 = 1079, B = 621586, arrivals 59/151. -/
theorem cell2_arrivals :
    iter 59 621586 = 1 ∧ iter 151 5594273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621586 ↔ P 5594273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 621586 = iter 150 5594273 := by
  decide +kernel
/-- Cell 3 at j = 134: u = 11 + 134*16 = 2155, B = 1241362, arrivals 114/198. -/
theorem cell3_arrivals :
    iter 114 1241362 = 1 ∧ iter 198 11172257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1241362 ↔ P 11172257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 1241362 = iter 197 11172257 := by
  decide +kernel
/-- Cell 4 at j = 134: u = 19 + 134*32 = 4307, B = 2480914, arrivals 77/107. -/
theorem cell4_arrivals :
    iter 77 2480914 = 1 ∧ iter 107 22328225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2480914 ↔ P 22328225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 2480914 = iter 106 22328225 := by
  decide +kernel
/-- Cell 5 at j = 134: u = 3 + 134*64 = 8579, B = 4941586, arrivals 143/154. -/
theorem cell5_arrivals :
    iter 143 4941586 = 1 ∧ iter 154 44474273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4941586 ↔ P 44474273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 4941586 ≠ iter k 44474273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 134: u = 99 + 134*128 = 17251, B = 9936658, arrivals 125/98. -/
theorem cell6_arrivals :
    iter 125 9936658 = 1 ∧ iter 98 89429921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9936658 ↔ P 89429921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 9936658 ≠ iter k 89429921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 134: u = 35 + 134*256 = 34339, B = 19779346, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 19779346 = 1 ∧ iter 80 178014113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19779346 ↔ P 178014113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 58, value 524. -/
theorem cell7_meet : iter 58 19779346 = iter 58 178014113 := by
  decide +kernel
/-- Cell 8 at j = 134: u = 419 + 134*512 = 69027, B = 39759634, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 39759634 = 1 ∧ iter 100 357836705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39759634 ↔ P 357836705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 1416872. -/
theorem cell8_meet : iter 27 39759634 = iter 27 357836705 := by
  decide +kernel
/-- Cell 9 at j = 134: u = 675 + 134*1024 = 137891, B = 79425298, arrivals 112/185. -/
theorem cell9_arrivals :
    iter 112 79425298 = 1 ∧ iter 185 714827681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79425298 ↔ P 714827681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 79425298 ≠ iter k 714827681 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 134: u = 163 + 134*2048 = 274595, B = 158166802, arrivals 102/289. -/
theorem cell10_arrivals :
    iter 102 158166802 = 1 ∧ iter 289 1423501217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158166802 ↔ P 1423501217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 158166802 ≠ iter k 1423501217 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 134: u = 1187 + 134*4096 = 550051, B = 316829458, arrivals 130/160. -/
theorem cell11_arrivals :
    iter 130 316829458 = 1 ∧ iter 160 2851465121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316829458 ↔ P 2851465121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 316829458 = iter 159 2851465121 := by
  decide +kernel
/-- Cell 12 at j = 134: u = 7331 + 134*8192 = 1105059, B = 636514066, arrivals 85/188. -/
theorem cell12_arrivals :
    iter 85 636514066 = 1 ∧ iter 188 5728626593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636514066 ↔ P 5728626593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 636514066 ≠ iter k 5728626593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 134: u = 3235 + 134*16384 = 2198691, B = 1266446098, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 1266446098 = 1 ∧ iter 143 11398014881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1266446098 ↔ P 11398014881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 68, value 884. -/
theorem cell13_meet : iter 68 1266446098 = iter 68 11398014881 := by
  decide +kernel
/-- Cell 14 at j = 134: u = 11427 + 134*32768 = 4402339, B = 2535747346, arrivals 106/133. -/
theorem cell14_arrivals :
    iter 106 2535747346 = 1 ∧ iter 133 22821726113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2535747346 ↔ P 22821726113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2535747346 ≠ iter k 22821726113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 134: u = 27811 + 134*131072 = 17591459, B = 10132680466, arrivals 108/108. -/
theorem cell16_arrivals :
    iter 108 10132680466 = 1 ∧ iter 108 91194124193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10132680466 ↔ P 91194124193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 69, value 286274. -/
theorem cell16_meet : iter 69 10132680466 = iter 69 91194124193 := by
  decide +kernel
/-- Cell 17 at j = 134: u = 224419 + 134*262144 = 35351715, B = 20362587922, arrivals 74/166. -/
theorem cell17_arrivals :
    iter 74 20362587922 = 1 ∧ iter 166 183263291297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20362587922 ↔ P 183263291297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 20362587922 = iter 165 183263291297 := by
  decide +kernel
/-- Cell 18 at j = 134: u = 93347 + 134*524288 = 70347939, B = 40520412946, arrivals 232/156. -/
theorem cell18_arrivals :
    iter 232 40520412946 = 1 ∧ iter 156 364683716513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40520412946 ↔ P 364683716513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 40520412946 = iter 231 364683716513 := by
  decide +kernel
/-- Cell 28 at j = 134: u = 409824419 + 134*452984832 = 61109791907, B = 35199240138514, arrivals 199/194. -/
theorem cell28_arrivals :
    iter 199 35199240138514 = 1 ∧ iter 194 316793161246625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35199240138514 ↔ P 316793161246625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 35199240138514 ≠ iter k 316793161246625 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 134: [0, 5, 6, 9, 10, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 154450 ≠ iter k 1390049 ∧
    iter k 4941586 ≠ iter k 44474273 ∧
    iter k 9936658 ≠ iter k 89429921 ∧
    iter k 79425298 ≠ iter k 714827681 ∧
    iter k 158166802 ≠ iter k 1423501217 ∧
    iter k 636514066 ≠ iter k 5728626593 ∧
    iter k 2535747346 ≠ iter k 22821726113 ∧
    iter k 35199240138514 ≠ iter k 316793161246625 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ134

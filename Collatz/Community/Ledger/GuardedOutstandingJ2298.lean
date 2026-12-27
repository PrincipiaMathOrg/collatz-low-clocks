set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2298.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2298, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2298 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2298.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2298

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










/-- Cell 0 at j = 2298: u = 0 + 2298*2 = 4596, B = 2647378, arrivals 85/188. -/
theorem cell0_arrivals :
    iter 85 2647378 = 1 ∧ iter 188 23826401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2647378 ↔ P 23826401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2647378 ≠ iter k 23826401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2298: u = 1 + 2298*4 = 9193, B = 5295250, arrivals 86/86. -/
theorem cell1_arrivals :
    iter 86 5295250 = 1 ∧ iter 86 47657249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5295250 ↔ P 47657249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 894584. -/
theorem cell1_meet : iter 20 5295250 = iter 20 47657249 := by
  decide +kernel
/-- Cell 2 at j = 2298: u = 7 + 2298*8 = 18391, B = 10593298, arrivals 125/163. -/
theorem cell2_arrivals :
    iter 125 10593298 = 1 ∧ iter 163 95339681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10593298 ↔ P 95339681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 10593298 = iter 162 95339681 := by
  decide +kernel
/-- Cell 3 at j = 2298: u = 11 + 2298*16 = 36779, B = 21184786, arrivals 164/191. -/
theorem cell3_arrivals :
    iter 164 21184786 = 1 ∧ iter 191 190663073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21184786 ↔ P 190663073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21184786 ≠ iter k 190663073 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2298: u = 19 + 2298*32 = 73555, B = 42367762, arrivals 89/192. -/
theorem cell4_arrivals :
    iter 89 42367762 = 1 ∧ iter 192 381309857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42367762 ↔ P 381309857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42367762 ≠ iter k 381309857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2298: u = 3 + 2298*64 = 147075, B = 84715282, arrivals 193/139. -/
theorem cell5_arrivals :
    iter 193 84715282 = 1 ∧ iter 139 762437537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84715282 ↔ P 762437537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 84715282 = iter 192 762437537 := by
  decide +kernel
/-- Cell 6 at j = 2298: u = 99 + 2298*128 = 294243, B = 169484050, arrivals 186/167. -/
theorem cell6_arrivals :
    iter 186 169484050 = 1 ∧ iter 167 1525356449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169484050 ↔ P 1525356449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 169484050 ≠ iter k 1525356449 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2298: u = 35 + 2298*256 = 588323, B = 338874130, arrivals 195/92. -/
theorem cell7_arrivals :
    iter 195 338874130 = 1 ∧ iter 92 3049867169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338874130 ↔ P 3049867169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 338874130 ≠ iter k 3049867169 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2298: u = 419 + 2298*512 = 1176995, B = 677949202, arrivals 188/188. -/
theorem cell8_arrivals :
    iter 188 677949202 = 1 ∧ iter 188 6101542817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677949202 ↔ P 6101542817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 257699495. -/
theorem cell8_meet : iter 22 677949202 = iter 22 6101542817 := by
  decide +kernel
/-- Cell 9 at j = 2298: u = 675 + 2298*1024 = 2353827, B = 1355804434, arrivals 94/197. -/
theorem cell9_arrivals :
    iter 94 1355804434 = 1 ∧ iter 197 12202239905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1355804434 ↔ P 12202239905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1355804434 ≠ iter k 12202239905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2298: u = 163 + 2298*2048 = 4706467, B = 2710925074, arrivals 95/179. -/
theorem cell10_arrivals :
    iter 95 2710925074 = 1 ∧ iter 179 24398325665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2710925074 ↔ P 24398325665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2710925074 = iter 178 24398325665 := by
  decide +kernel
/-- Cell 11 at j = 2298: u = 1187 + 2298*4096 = 9413795, B = 5422346002, arrivals 142/96. -/
theorem cell11_arrivals :
    iter 142 5422346002 = 1 ∧ iter 96 48801114017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5422346002 ↔ P 48801114017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 5422346002 = iter 141 48801114017 := by
  decide +kernel
/-- Cell 12 at j = 2298: u = 7331 + 2298*8192 = 18832547, B = 10847547154, arrivals 173/246. -/
theorem cell12_arrivals :
    iter 173 10847547154 = 1 ∧ iter 246 97627924385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10847547154 ↔ P 97627924385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10847547154 ≠ iter k 97627924385 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2298: u = 3235 + 2298*16384 = 37653667, B = 21688512274, arrivals 220/174. -/
theorem cell13_arrivals :
    iter 220 21688512274 = 1 ∧ iter 174 195196610465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21688512274 ↔ P 195196610465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 21688512274 = iter 219 195196610465 := by
  decide +kernel
/-- Cell 14 at j = 2298: u = 11427 + 2298*32768 = 75312291, B = 43379879698, arrivals 129/129. -/
theorem cell14_arrivals :
    iter 129 43379879698 = 1 ∧ iter 129 390418917281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43379879698 ↔ P 390418917281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 78, value 581672. -/
theorem cell14_meet : iter 78 43379879698 = iter 78 390418917281 := by
  decide +kernel
/-- Cell 16 at j = 2298: u = 27811 + 2298*131072 = 301231267, B = 173509209874, arrivals 101/242. -/
theorem cell16_arrivals :
    iter 101 173509209874 = 1 ∧ iter 242 1561582888865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173509209874 ↔ P 1561582888865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 173509209874 ≠ iter k 1561582888865 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2298: u = 224419 + 2298*262144 = 602631331, B = 347115646738, arrivals 205/151. -/
theorem cell17_arrivals :
    iter 205 347115646738 = 1 ∧ iter 151 3124040820641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347115646738 ↔ P 3124040820641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 204, value 2. -/
theorem cell17_meet : iter 204 347115646738 = iter 204 3124040820641 := by
  decide +kernel
/-- Cell 18 at j = 2298: u = 93347 + 2298*524288 = 1204907171, B = 694026530578, arrivals 160/160. -/
theorem cell18_arrivals :
    iter 160 694026530578 = 1 ∧ iter 160 6246238775201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694026530578 ↔ P 6246238775201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 65285642. -/
theorem cell18_meet : iter 53 694026530578 = iter 53 6246238775201 := by
  decide +kernel
/-- Cell 28 at j = 2298: u = 409824419 + 2298*452984832 = 1041368968355, B = 599828525772562, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 599828525772562 = 1 ∧ iter 211 5398456731953057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599828525772562 ↔ P 5398456731953057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 165, value 5690. -/
theorem cell28_meet : iter 165 599828525772562 = iter 165 5398456731953057 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2298: [0, 3, 4, 6, 7, 9, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2647378 ≠ iter k 23826401 ∧
    iter k 21184786 ≠ iter k 190663073 ∧
    iter k 42367762 ≠ iter k 381309857 ∧
    iter k 169484050 ≠ iter k 1525356449 ∧
    iter k 338874130 ≠ iter k 3049867169 ∧
    iter k 1355804434 ≠ iter k 12202239905 ∧
    iter k 10847547154 ≠ iter k 97627924385 ∧
    iter k 173509209874 ≠ iter k 1561582888865 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2298

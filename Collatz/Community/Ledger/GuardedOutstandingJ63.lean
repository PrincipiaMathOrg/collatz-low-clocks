set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 63.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 63, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 63 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 63.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ63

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










/-- Cell 0 at j = 63: u = 0 + 63*2 = 126, B = 72658, arrivals 140/102. -/
theorem cell0_arrivals :
    iter 140 72658 = 1 ∧ iter 102 653921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72658 ↔ P 653921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 72658 = iter 139 653921 := by
  decide +kernel
/-- Cell 1 at j = 63: u = 1 + 63*4 = 253, B = 145810, arrivals 49/122. -/
theorem cell1_arrivals :
    iter 49 145810 = 1 ∧ iter 122 1312289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145810 ↔ P 1312289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 145810 ≠ iter k 1312289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 63: u = 7 + 63*8 = 511, B = 294418, arrivals 96/96. -/
theorem cell2_arrivals :
    iter 96 294418 = 1 ∧ iter 96 2649761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294418 ↔ P 2649761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 37, value 7472. -/
theorem cell2_meet : iter 37 294418 = iter 37 2649761 := by
  decide +kernel
/-- Cell 3 at j = 63: u = 11 + 63*16 = 1019, B = 587026, arrivals 113/124. -/
theorem cell3_arrivals :
    iter 113 587026 = 1 ∧ iter 124 5283233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587026 ↔ P 5283233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 587026 ≠ iter k 5283233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 63: u = 19 + 63*32 = 2035, B = 1172242, arrivals 71/71. -/
theorem cell4_arrivals :
    iter 71 1172242 = 1 ∧ iter 71 10550177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172242 ↔ P 10550177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 497. -/
theorem cell4_meet : iter 54 1172242 = iter 54 10550177 := by
  decide +kernel
/-- Cell 5 at j = 63: u = 3 + 63*64 = 4035, B = 2324242, arrivals 69/99. -/
theorem cell5_arrivals :
    iter 69 2324242 = 1 ∧ iter 99 20918177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2324242 ↔ P 20918177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 98, value 2. -/
theorem cell5_meet : iter 98 2324242 = iter 98 20918177 := by
  decide +kernel
/-- Cell 6 at j = 63: u = 99 + 63*128 = 8163, B = 4701970, arrivals 89/89. -/
theorem cell6_arrivals :
    iter 89 4701970 = 1 ∧ iter 89 42317729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4701970 ↔ P 42317729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 74, value 38. -/
theorem cell6_meet : iter 74 4701970 = iter 74 42317729 := by
  decide +kernel
/-- Cell 7 at j = 63: u = 35 + 63*256 = 16163, B = 9309970, arrivals 188/188. -/
theorem cell7_arrivals :
    iter 188 9309970 = 1 ∧ iter 188 83789729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9309970 ↔ P 83789729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 2097110. -/
theorem cell7_meet : iter 18 9309970 = iter 18 83789729 := by
  decide +kernel
/-- Cell 8 at j = 63: u = 419 + 63*512 = 32675, B = 18820882, arrivals 137/118. -/
theorem cell8_arrivals :
    iter 137 18820882 = 1 ∧ iter 118 169387937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18820882 ↔ P 169387937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 18820882 ≠ iter k 169387937 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 63: u = 675 + 63*1024 = 65187, B = 37547794, arrivals 92/119. -/
theorem cell9_arrivals :
    iter 92 37547794 = 1 ∧ iter 119 337930145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37547794 ↔ P 337930145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 37547794 ≠ iter k 337930145 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 63: u = 163 + 63*2048 = 129187, B = 74411794, arrivals 112/112. -/
theorem cell10_arrivals :
    iter 112 74411794 = 1 ∧ iter 112 669706145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74411794 ↔ P 669706145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 97, value 38. -/
theorem cell10_meet : iter 97 74411794 = iter 97 669706145 := by
  decide +kernel
/-- Cell 11 at j = 63: u = 1187 + 63*4096 = 259235, B = 149319442, arrivals 132/178. -/
theorem cell11_arrivals :
    iter 132 149319442 = 1 ∧ iter 178 1343874977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149319442 ↔ P 1343874977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 149319442 = iter 177 1343874977 := by
  decide +kernel
/-- Cell 12 at j = 63: u = 7331 + 63*8192 = 523427, B = 301494034, arrivals 106/125. -/
theorem cell12_arrivals :
    iter 106 301494034 = 1 ∧ iter 125 2713446305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301494034 ↔ P 2713446305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 301494034 ≠ iter k 2713446305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 63: u = 3235 + 63*16384 = 1035427, B = 596406034, arrivals 218/218. -/
theorem cell13_arrivals :
    iter 218 596406034 = 1 ∧ iter 218 5367654305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596406034 ↔ P 5367654305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 378695. -/
theorem cell13_meet : iter 55 596406034 = iter 55 5367654305 := by
  decide +kernel
/-- Cell 14 at j = 63: u = 11427 + 63*32768 = 2075811, B = 1195667218, arrivals 154/195. -/
theorem cell14_arrivals :
    iter 154 1195667218 = 1 ∧ iter 195 10761004961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195667218 ↔ P 10761004961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1195667218 ≠ iter k 10761004961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 63: u = 27811 + 63*131072 = 8285347, B = 4772359954, arrivals 183/183. -/
theorem cell16_arrivals :
    iter 183 4772359954 = 1 ∧ iter 183 42951239585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4772359954 ↔ P 42951239585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 2242100. -/
theorem cell16_meet : iter 38 4772359954 = iter 38 42951239585 := by
  decide +kernel
/-- Cell 17 at j = 63: u = 224419 + 63*262144 = 16739491, B = 9641946898, arrivals 157/157. -/
theorem cell17_arrivals :
    iter 157 9641946898 = 1 ∧ iter 157 86777522081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9641946898 ↔ P 86777522081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 72, value 11351. -/
theorem cell17_meet : iter 72 9641946898 = iter 72 86777522081 := by
  decide +kernel
/-- Cell 18 at j = 63: u = 93347 + 63*524288 = 33123491, B = 19079130898, arrivals 120/139. -/
theorem cell18_arrivals :
    iter 120 19079130898 = 1 ∧ iter 139 171712178081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19079130898 ↔ P 171712178081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 19079130898 ≠ iter k 171712178081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 63: u = 409824419 + 63*452984832 = 28947868835, B = 16673972449042, arrivals 190/190. -/
theorem cell28_arrivals :
    iter 190 16673972449042 = 1 ∧ iter 190 150065752041377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16673972449042 ↔ P 150065752041377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 3304793783. -/
theorem cell28_meet : iter 44 16673972449042 = iter 44 150065752041377 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 63: [1, 3, 8, 9, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 145810 ≠ iter k 1312289 ∧
    iter k 587026 ≠ iter k 5283233 ∧
    iter k 18820882 ≠ iter k 169387937 ∧
    iter k 37547794 ≠ iter k 337930145 ∧
    iter k 301494034 ≠ iter k 2713446305 ∧
    iter k 1195667218 ≠ iter k 10761004961 ∧
    iter k 19079130898 ≠ iter k 171712178081 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ63

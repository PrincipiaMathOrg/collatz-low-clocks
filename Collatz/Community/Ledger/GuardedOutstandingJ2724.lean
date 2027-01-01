set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2724.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2724, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2724 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2724.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2724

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










/-- Cell 0 at j = 2724: u = 0 + 2724*2 = 5448, B = 3138130, arrivals 90/139. -/
theorem cell0_arrivals :
    iter 90 3138130 = 1 ∧ iter 139 28243169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3138130 ↔ P 28243169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3138130 ≠ iter k 28243169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2724: u = 1 + 2724*4 = 10897, B = 6276754, arrivals 72/148. -/
theorem cell1_arrivals :
    iter 72 6276754 = 1 ∧ iter 148 56490785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6276754 ↔ P 56490785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 6276754 = iter 147 56490785 := by
  decide +kernel
/-- Cell 2 at j = 2724: u = 7 + 2724*8 = 21799, B = 12556306, arrivals 92/95. -/
theorem cell2_arrivals :
    iter 92 12556306 = 1 ∧ iter 95 113006753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12556306 ↔ P 113006753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12556306 ≠ iter k 113006753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2724: u = 11 + 2724*16 = 43595, B = 25110802, arrivals 196/196. -/
theorem cell3_arrivals :
    iter 196 25110802 = 1 ∧ iter 196 225997217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25110802 ↔ P 225997217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 6450167. -/
theorem cell3_meet : iter 40 25110802 = iter 40 225997217 := by
  decide +kernel
/-- Cell 4 at j = 2724: u = 19 + 2724*32 = 87187, B = 50219794, arrivals 94/94. -/
theorem cell4_arrivals :
    iter 94 50219794 = 1 ∧ iter 94 451978145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50219794 ↔ P 451978145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 2828054. -/
theorem cell4_meet : iter 20 50219794 = iter 20 451978145 := by
  decide +kernel
/-- Cell 5 at j = 2724: u = 3 + 2724*64 = 174339, B = 100419346, arrivals 179/198. -/
theorem cell5_arrivals :
    iter 179 100419346 = 1 ∧ iter 198 903774113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100419346 ↔ P 903774113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100419346 ≠ iter k 903774113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2724: u = 99 + 2724*128 = 348771, B = 200892178, arrivals 107/99. -/
theorem cell6_arrivals :
    iter 107 200892178 = 1 ∧ iter 99 1808029601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200892178 ↔ P 1808029601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 2. -/
theorem cell6_meet : iter 106 200892178 = iter 106 1808029601 := by
  decide +kernel
/-- Cell 7 at j = 2724: u = 35 + 2724*256 = 697379, B = 401690386, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 401690386 = 1 ∧ iter 143 3615213473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401690386 ↔ P 3615213473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40214396. -/
theorem cell7_meet : iter 16 401690386 = iter 16 3615213473 := by
  decide +kernel
/-- Cell 8 at j = 2724: u = 419 + 2724*512 = 1395107, B = 803581714, arrivals 201/136. -/
theorem cell8_arrivals :
    iter 201 803581714 = 1 ∧ iter 136 7232235425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803581714 ↔ P 7232235425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 803581714 ≠ iter k 7232235425 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2724: u = 675 + 2724*1024 = 2790051, B = 1607069458, arrivals 99/202. -/
theorem cell9_arrivals :
    iter 99 1607069458 = 1 ∧ iter 202 14463625121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1607069458 ↔ P 14463625121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1607069458 ≠ iter k 14463625121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2724: u = 163 + 2724*2048 = 5578915, B = 3213455122, arrivals 176/100. -/
theorem cell10_arrivals :
    iter 176 3213455122 = 1 ∧ iter 100 28921096097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3213455122 ↔ P 28921096097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 3213455122 = iter 175 28921096097 := by
  decide +kernel
/-- Cell 11 at j = 2724: u = 1187 + 2724*4096 = 11158691, B = 6427406098, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 6427406098 = 1 ∧ iter 101 57846654881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6427406098 ↔ P 57846654881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 101798390. -/
theorem cell11_meet : iter 25 6427406098 = iter 25 57846654881 := by
  decide +kernel
/-- Cell 12 at j = 2724: u = 7331 + 2724*8192 = 22322339, B = 12857667346, arrivals 102/270. -/
theorem cell12_arrivals :
    iter 102 12857667346 = 1 ∧ iter 270 115719006113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12857667346 ↔ P 115719006113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 269, value 2. -/
theorem cell12_meet : iter 269 12857667346 = iter 269 115719006113 := by
  decide +kernel
/-- Cell 13 at j = 2724: u = 3235 + 2724*16384 = 44633251, B = 25708752658, arrivals 160/252. -/
theorem cell13_arrivals :
    iter 160 25708752658 = 1 ∧ iter 252 231378773921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25708752658 ↔ P 231378773921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 251, value 2. -/
theorem cell13_meet : iter 251 25708752658 = iter 251 231378773921 := by
  decide +kernel
/-- Cell 14 at j = 2724: u = 11427 + 2724*32768 = 89271459, B = 51420360466, arrivals 161/188. -/
theorem cell14_arrivals :
    iter 161 51420360466 = 1 ∧ iter 188 462783244193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51420360466 ↔ P 462783244193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51420360466 ≠ iter k 462783244193 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2724: u = 27811 + 2724*131072 = 357067939, B = 205671132946, arrivals 209/228. -/
theorem cell16_arrivals :
    iter 209 205671132946 = 1 ∧ iter 228 1851040196513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205671132946 ↔ P 1851040196513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 205671132946 ≠ iter k 1851040196513 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2724: u = 224419 + 2724*262144 = 714304675, B = 411439492882, arrivals 110/191. -/
theorem cell17_arrivals :
    iter 110 411439492882 = 1 ∧ iter 191 3702955435937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411439492882 ↔ P 3702955435937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 411439492882 ≠ iter k 3702955435937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2724: u = 93347 + 2724*524288 = 1428253859, B = 822674222866, arrivals 165/108. -/
theorem cell18_arrivals :
    iter 165 822674222866 = 1 ∧ iter 108 7404068005793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822674222866 ↔ P 7404068005793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 822674222866 ≠ iter k 7404068005793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2724: u = 409824419 + 2724*452984832 = 1234340506787, B = 710980131909394, arrivals 162/162. -/
theorem cell28_arrivals :
    iter 162 710980131909394 = 1 ∧ iter 162 6398821187184545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710980131909394 ↔ P 6398821187184545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 535043447156. -/
theorem cell28_meet : iter 50 710980131909394 = iter 50 6398821187184545 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2724: [0, 2, 5, 8, 9, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3138130 ≠ iter k 28243169 ∧
    iter k 12556306 ≠ iter k 113006753 ∧
    iter k 100419346 ≠ iter k 903774113 ∧
    iter k 803581714 ≠ iter k 7232235425 ∧
    iter k 1607069458 ≠ iter k 14463625121 ∧
    iter k 51420360466 ≠ iter k 462783244193 ∧
    iter k 205671132946 ≠ iter k 1851040196513 ∧
    iter k 411439492882 ≠ iter k 3702955435937 ∧
    iter k 822674222866 ≠ iter k 7404068005793 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2724

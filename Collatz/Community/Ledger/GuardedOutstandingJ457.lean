set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 457.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 457, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 457 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 457.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ457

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










/-- Cell 0 at j = 457: u = 0 + 457*2 = 914, B = 526546, arrivals 100/84. -/
theorem cell0_arrivals :
    iter 100 526546 = 1 ∧ iter 84 4738913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526546 ↔ P 4738913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 526546 = iter 99 4738913 := by
  decide +kernel
/-- Cell 1 at j = 457: u = 1 + 457*4 = 1829, B = 1053586, arrivals 101/85. -/
theorem cell1_arrivals :
    iter 101 1053586 = 1 ∧ iter 85 9482273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053586 ↔ P 9482273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 1053586 = iter 100 9482273 := by
  decide +kernel
/-- Cell 2 at j = 457: u = 7 + 457*8 = 3663, B = 2109970, arrivals 72/140. -/
theorem cell2_arrivals :
    iter 72 2109970 = 1 ∧ iter 140 18989729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2109970 ↔ P 18989729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 2109970 = iter 139 18989729 := by
  decide +kernel
/-- Cell 3 at j = 457: u = 11 + 457*16 = 7323, B = 4218130, arrivals 119/176. -/
theorem cell3_arrivals :
    iter 119 4218130 = 1 ∧ iter 176 37963169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4218130 ↔ P 37963169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4218130 ≠ iter k 37963169 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 457: u = 19 + 457*32 = 14643, B = 8434450, arrivals 77/112. -/
theorem cell4_arrivals :
    iter 77 8434450 = 1 ∧ iter 112 75910049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8434450 ↔ P 75910049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8434450 ≠ iter k 75910049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 457: u = 3 + 457*64 = 29251, B = 16848658, arrivals 121/121. -/
theorem cell5_arrivals :
    iter 121 16848658 = 1 ∧ iter 121 151637921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16848658 ↔ P 151637921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 675470. -/
theorem cell5_meet : iter 30 16848658 = iter 30 151637921 := by
  decide +kernel
/-- Cell 6 at j = 457: u = 99 + 457*128 = 58595, B = 33750802, arrivals 179/179. -/
theorem cell6_arrivals :
    iter 179 33750802 = 1 ∧ iter 179 303757217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33750802 ↔ P 303757217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 5701880. -/
theorem cell6_meet : iter 20 33750802 = iter 20 303757217 := by
  decide +kernel
/-- Cell 7 at j = 457: u = 35 + 457*256 = 117027, B = 67407634, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 67407634 = 1 ∧ iter 161 606668705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67407634 ↔ P 606668705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 10122563. -/
theorem cell7_meet : iter 17 67407634 = iter 17 606668705 := by
  decide +kernel
/-- Cell 8 at j = 457: u = 419 + 457*512 = 234403, B = 135016210, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 135016210 = 1 ∧ iter 143 1215145889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135016210 ↔ P 1215145889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 7603238. -/
theorem cell8_meet : iter 20 135016210 = iter 20 1215145889 := by
  decide +kernel
/-- Cell 9 at j = 457: u = 675 + 457*1024 = 468643, B = 269938450, arrivals 79/79. -/
theorem cell9_arrivals :
    iter 79 269938450 = 1 ∧ iter 79 2429446049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269938450 ↔ P 2429446049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 7600592. -/
theorem cell9_meet : iter 21 269938450 = iter 21 2429446049 := by
  decide +kernel
/-- Cell 10 at j = 457: u = 163 + 457*2048 = 936099, B = 539193106, arrivals 202/194. -/
theorem cell10_arrivals :
    iter 202 539193106 = 1 ∧ iter 194 4852737953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539193106 ↔ P 4852737953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 539193106 = iter 201 4852737953 := by
  decide +kernel
/-- Cell 11 at j = 457: u = 1187 + 457*4096 = 1873059, B = 1078882066, arrivals 184/195. -/
theorem cell11_arrivals :
    iter 184 1078882066 = 1 ∧ iter 195 9709938593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078882066 ↔ P 9709938593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1078882066 ≠ iter k 9709938593 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 457: u = 7331 + 457*8192 = 3751075, B = 2160619282, arrivals 85/85. -/
theorem cell12_arrivals :
    iter 85 2160619282 = 1 ∧ iter 85 19445573537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2160619282 ↔ P 19445573537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 49, value 361325. -/
theorem cell12_meet : iter 49 2160619282 = iter 49 19445573537 := by
  decide +kernel
/-- Cell 13 at j = 457: u = 3235 + 457*16384 = 7490723, B = 4314656530, arrivals 186/186. -/
theorem cell13_arrivals :
    iter 186 4314656530 = 1 ∧ iter 186 38831908769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4314656530 ↔ P 38831908769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 70, value 60950. -/
theorem cell13_meet : iter 70 4314656530 = iter 70 38831908769 := by
  decide +kernel
/-- Cell 14 at j = 457: u = 11427 + 457*32768 = 14986403, B = 8632168210, arrivals 198/133. -/
theorem cell14_arrivals :
    iter 198 8632168210 = 1 ∧ iter 133 77689513889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8632168210 ↔ P 77689513889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8632168210 ≠ iter k 77689513889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 457: u = 27811 + 457*131072 = 59927715, B = 34518363922, arrivals 132/132. -/
theorem cell16_arrivals :
    iter 132 34518363922 = 1 ∧ iter 132 310665275297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34518363922 ↔ P 310665275297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 21622727. -/
theorem cell16_meet : iter 36 34518363922 = iter 36 310665275297 := by
  decide +kernel
/-- Cell 17 at j = 457: u = 224419 + 457*262144 = 120024227, B = 69133954834, arrivals 377/209. -/
theorem cell17_arrivals :
    iter 377 69133954834 = 1 ∧ iter 209 622205593505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69133954834 ↔ P 622205593505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 376, value 2. -/
theorem cell17_meet : iter 376 69133954834 = iter 376 622205593505 := by
  decide +kernel
/-- Cell 18 at j = 457: u = 93347 + 457*524288 = 239692963, B = 138063146770, arrivals 186/172. -/
theorem cell18_arrivals :
    iter 186 138063146770 = 1 ∧ iter 172 1242568320929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138063146770 ↔ P 1242568320929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 138063146770 = iter 185 1242568320929 := by
  decide +kernel
/-- Cell 28 at j = 457: u = 409824419 + 457*452984832 = 207423892643, B = 119476162162450, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 119476162162450 = 1 ∧ iter 158 1075285459462049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119476162162450 ↔ P 1075285459462049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 84196495973. -/
theorem cell28_meet : iter 39 119476162162450 = iter 39 1075285459462049 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 457: [3, 4, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4218130 ≠ iter k 37963169 ∧
    iter k 8434450 ≠ iter k 75910049 ∧
    iter k 1078882066 ≠ iter k 9709938593 ∧
    iter k 8632168210 ≠ iter k 77689513889 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ457

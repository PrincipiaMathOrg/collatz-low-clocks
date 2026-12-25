set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1969.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1969, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1969 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1969.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1969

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










/-- Cell 0 at j = 1969: u = 0 + 1969*2 = 3938, B = 2268370, arrivals 80/202. -/
theorem cell0_arrivals :
    iter 80 2268370 = 1 ∧ iter 202 20415329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2268370 ↔ P 20415329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 201, value 2. -/
theorem cell0_meet : iter 201 2268370 = iter 201 20415329 := by
  decide +kernel
/-- Cell 1 at j = 1969: u = 1 + 1969*4 = 7877, B = 4537234, arrivals 119/119. -/
theorem cell1_arrivals :
    iter 119 4537234 = 1 ∧ iter 119 40835105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4537234 ↔ P 40835105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 10793. -/
theorem cell1_meet : iter 42 4537234 = iter 42 40835105 := by
  decide +kernel
/-- Cell 2 at j = 1969: u = 7 + 1969*8 = 15759, B = 9077266, arrivals 147/128. -/
theorem cell2_arrivals :
    iter 147 9077266 = 1 ∧ iter 128 81695393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9077266 ↔ P 81695393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9077266 ≠ iter k 81695393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1969: u = 11 + 1969*16 = 31515, B = 18152722, arrivals 167/121. -/
theorem cell3_arrivals :
    iter 167 18152722 = 1 ∧ iter 121 163374497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18152722 ↔ P 163374497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 166, value 2. -/
theorem cell3_meet : iter 166 18152722 = iter 166 163374497 := by
  decide +kernel
/-- Cell 4 at j = 1969: u = 19 + 1969*32 = 63027, B = 36303634, arrivals 168/130. -/
theorem cell4_arrivals :
    iter 168 36303634 = 1 ∧ iter 130 326732705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36303634 ↔ P 326732705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 167, value 2. -/
theorem cell4_meet : iter 167 36303634 = iter 167 326732705 := by
  decide +kernel
/-- Cell 5 at j = 1969: u = 3 + 1969*64 = 126019, B = 72587026, arrivals 131/123. -/
theorem cell5_arrivals :
    iter 131 72587026 = 1 ∧ iter 123 653283233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72587026 ↔ P 653283233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 130, value 2. -/
theorem cell5_meet : iter 130 72587026 = iter 130 653283233 := by
  decide +kernel
/-- Cell 6 at j = 1969: u = 99 + 1969*128 = 252131, B = 145227538, arrivals 170/170. -/
theorem cell6_arrivals :
    iter 170 145227538 = 1 ∧ iter 170 1307047841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145227538 ↔ P 1307047841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 9200558. -/
theorem cell6_meet : iter 23 145227538 = iter 23 1307047841 := by
  decide +kernel
/-- Cell 7 at j = 1969: u = 35 + 1969*256 = 504099, B = 290361106, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 290361106 = 1 ∧ iter 171 2613249953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290361106 ↔ P 2613249953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 43603346. -/
theorem cell7_meet : iter 17 290361106 = iter 17 2613249953 := by
  decide +kernel
/-- Cell 8 at j = 1969: u = 419 + 1969*512 = 1008547, B = 580923154, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 580923154 = 1 ∧ iter 126 5228308385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580923154 ↔ P 5228308385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 49070738. -/
theorem cell8_meet : iter 21 580923154 = iter 21 5228308385 := by
  decide +kernel
/-- Cell 9 at j = 1969: u = 675 + 1969*1024 = 2016931, B = 1161752338, arrivals 173/173. -/
theorem cell9_arrivals :
    iter 173 1161752338 = 1 ∧ iter 173 10455771041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1161752338 ↔ P 10455771041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 49066769. -/
theorem cell9_meet : iter 22 1161752338 = iter 22 10455771041 := by
  decide +kernel
/-- Cell 10 at j = 1969: u = 163 + 1969*2048 = 4032675, B = 2322820882, arrivals 71/166. -/
theorem cell10_arrivals :
    iter 71 2322820882 = 1 ∧ iter 166 20905387937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2322820882 ↔ P 20905387937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2322820882 ≠ iter k 20905387937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1969: u = 1187 + 1969*4096 = 8066211, B = 4646137618, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 4646137618 = 1 ∧ iter 137 41815238561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4646137618 ↔ P 41815238561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 1244576. -/
theorem cell11_meet : iter 61 4646137618 = iter 61 41815238561 := by
  decide +kernel
/-- Cell 12 at j = 1969: u = 7331 + 1969*8192 = 16137379, B = 9295130386, arrivals 157/157. -/
theorem cell12_arrivals :
    iter 157 9295130386 = 1 ∧ iter 157 83656173473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9295130386 ↔ P 83656173473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 151, value 20. -/
theorem cell12_meet : iter 151 9295130386 = iter 151 83656173473 := by
  decide +kernel
/-- Cell 13 at j = 1969: u = 3235 + 1969*16384 = 32263331, B = 18583678738, arrivals 112/215. -/
theorem cell13_arrivals :
    iter 112 18583678738 = 1 ∧ iter 215 167253108641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18583678738 ↔ P 167253108641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18583678738 ≠ iter k 167253108641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1969: u = 11427 + 1969*32768 = 64531619, B = 37170212626, arrivals 140/281. -/
theorem cell14_arrivals :
    iter 140 37170212626 = 1 ∧ iter 281 334531913633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37170212626 ↔ P 334531913633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37170212626 ≠ iter k 334531913633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1969: u = 27811 + 1969*131072 = 258108579, B = 148670541586, arrivals 180/115. -/
theorem cell16_arrivals :
    iter 180 148670541586 = 1 ∧ iter 115 1338034874273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148670541586 ↔ P 1338034874273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 148670541586 ≠ iter k 1338034874273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1969: u = 224419 + 1969*262144 = 516385955, B = 297438310162, arrivals 143/124. -/
theorem cell17_arrivals :
    iter 143 297438310162 = 1 ∧ iter 124 2676944791457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297438310162 ↔ P 2676944791457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 297438310162 ≠ iter k 2676944791457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1969: u = 93347 + 1969*524288 = 1032416419, B = 594671857426, arrivals 182/117. -/
theorem cell18_arrivals :
    iter 182 594671857426 = 1 ∧ iter 117 5352046716833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594671857426 ↔ P 5352046716833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 594671857426 ≠ iter k 5352046716833 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1969: u = 409824419 + 1969*452984832 = 892336958627, B = 513986088169234, arrivals 252/187. -/
theorem cell28_arrivals :
    iter 252 513986088169234 = 1 ∧ iter 187 4625874793523105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513986088169234 ↔ P 4625874793523105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 513986088169234 ≠ iter k 4625874793523105 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1969: [2, 10, 13, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9077266 ≠ iter k 81695393 ∧
    iter k 2322820882 ≠ iter k 20905387937 ∧
    iter k 18583678738 ≠ iter k 167253108641 ∧
    iter k 37170212626 ≠ iter k 334531913633 ∧
    iter k 148670541586 ≠ iter k 1338034874273 ∧
    iter k 297438310162 ≠ iter k 2676944791457 ∧
    iter k 594671857426 ≠ iter k 5352046716833 ∧
    iter k 513986088169234 ≠ iter k 4625874793523105 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1969

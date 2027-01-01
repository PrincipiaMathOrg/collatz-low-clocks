set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1937.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1937, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1937 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1937.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1937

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










/-- Cell 0 at j = 1937: u = 0 + 1937*2 = 3874, B = 2231506, arrivals 80/183. -/
theorem cell0_arrivals :
    iter 80 2231506 = 1 ∧ iter 183 20083553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2231506 ↔ P 20083553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2231506 ≠ iter k 20083553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1937: u = 1 + 1937*4 = 7749, B = 4463506, arrivals 81/203. -/
theorem cell1_arrivals :
    iter 81 4463506 = 1 ∧ iter 203 40171553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4463506 ↔ P 40171553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 202, value 2. -/
theorem cell1_meet : iter 202 4463506 = iter 202 40171553 := by
  decide +kernel
/-- Cell 2 at j = 1937: u = 7 + 1937*8 = 15503, B = 8929810, arrivals 82/82. -/
theorem cell2_arrivals :
    iter 82 8929810 = 1 ∧ iter 82 80368289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8929810 ↔ P 80368289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 21, value 251435. -/
theorem cell2_meet : iter 21 8929810 = iter 21 80368289 := by
  decide +kernel
/-- Cell 3 at j = 1937: u = 11 + 1937*16 = 31003, B = 17857810, arrivals 110/110. -/
theorem cell3_arrivals :
    iter 110 17857810 = 1 ∧ iter 110 160720289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17857810 ↔ P 160720289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 28316. -/
theorem cell3_meet : iter 41 17857810 = iter 41 160720289 := by
  decide +kernel
/-- Cell 4 at j = 1937: u = 19 + 1937*32 = 62003, B = 35713810, arrivals 84/206. -/
theorem cell4_arrivals :
    iter 84 35713810 = 1 ∧ iter 206 321424289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35713810 ↔ P 321424289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 205, value 2. -/
theorem cell4_meet : iter 205 35713810 = iter 205 321424289 := by
  decide +kernel
/-- Cell 5 at j = 1937: u = 3 + 1937*64 = 123971, B = 71407378, arrivals 142/85. -/
theorem cell5_arrivals :
    iter 142 71407378 = 1 ∧ iter 85 642666401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71407378 ↔ P 642666401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 71407378 ≠ iter k 642666401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1937: u = 99 + 1937*128 = 248035, B = 142868242, arrivals 208/208. -/
theorem cell6_arrivals :
    iter 208 142868242 = 1 ∧ iter 208 1285814177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142868242 ↔ P 1285814177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 12068120. -/
theorem cell6_meet : iter 21 142868242 = iter 21 1285814177 := by
  decide +kernel
/-- Cell 7 at j = 1937: u = 35 + 1937*256 = 495907, B = 285642514, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 285642514 = 1 ∧ iter 144 2570782625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285642514 ↔ P 2570782625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 42894758. -/
theorem cell7_meet : iter 17 285642514 = iter 17 2570782625 := by
  decide +kernel
/-- Cell 8 at j = 1937: u = 419 + 1937*512 = 992163, B = 571485970, arrivals 134/115. -/
theorem cell8_arrivals :
    iter 134 571485970 = 1 ∧ iter 115 5143373729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571485970 ↔ P 5143373729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 571485970 ≠ iter k 5143373729 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1937: u = 675 + 1937*1024 = 1984163, B = 1142877970, arrivals 119/138. -/
theorem cell9_arrivals :
    iter 119 1142877970 = 1 ∧ iter 138 10285901729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1142877970 ↔ P 10285901729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1142877970 ≠ iter k 10285901729 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1937: u = 163 + 1937*2048 = 3967139, B = 2285072146, arrivals 90/239. -/
theorem cell10_arrivals :
    iter 90 2285072146 = 1 ∧ iter 239 20565649313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2285072146 ↔ P 20565649313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2285072146 ≠ iter k 20565649313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1937: u = 1187 + 1937*4096 = 7935139, B = 4570640146, arrivals 121/121. -/
theorem cell11_arrivals :
    iter 121 4570640146 = 1 ∧ iter 121 41135761313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4570640146 ↔ P 41135761313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 122159144. -/
theorem cell11_meet : iter 29 4570640146 = iter 29 41135761313 := by
  decide +kernel
/-- Cell 12 at j = 1937: u = 7331 + 1937*8192 = 15875235, B = 9144135442, arrivals 138/130. -/
theorem cell12_arrivals :
    iter 138 9144135442 = 1 ∧ iter 130 82297218977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9144135442 ↔ P 82297218977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 2. -/
theorem cell12_meet : iter 137 9144135442 = iter 137 82297218977 := by
  decide +kernel
/-- Cell 13 at j = 1937: u = 3235 + 1937*16384 = 31739043, B = 18281688850, arrivals 196/139. -/
theorem cell13_arrivals :
    iter 196 18281688850 = 1 ∧ iter 139 164535199649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18281688850 ↔ P 164535199649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18281688850 ≠ iter k 164535199649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1937: u = 11427 + 1937*32768 = 63483043, B = 36566232850, arrivals 197/216. -/
theorem cell14_arrivals :
    iter 197 36566232850 = 1 ∧ iter 216 329096095649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36566232850 ↔ P 329096095649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36566232850 ≠ iter k 329096095649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1937: u = 27811 + 1937*131072 = 253914275, B = 146254622482, arrivals 96/180. -/
theorem cell16_arrivals :
    iter 96 146254622482 = 1 ∧ iter 180 1316291602337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146254622482 ↔ P 1316291602337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 146254622482 = iter 179 1316291602337 := by
  decide +kernel
/-- Cell 17 at j = 1937: u = 224419 + 1937*262144 = 507997347, B = 292606471954, arrivals 181/146. -/
theorem cell17_arrivals :
    iter 181 292606471954 = 1 ∧ iter 146 2633458247585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292606471954 ↔ P 2633458247585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 292606471954 ≠ iter k 2633458247585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1937: u = 93347 + 1937*524288 = 1015639203, B = 585008181010, arrivals 201/209. -/
theorem cell18_arrivals :
    iter 201 585008181010 = 1 ∧ iter 209 5265073629089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585008181010 ↔ P 5265073629089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 585008181010 = iter 208 5265073629089 := by
  decide +kernel
/-- Cell 28 at j = 1937: u = 409824419 + 1937*452984832 = 877841444003, B = 505636671745810, arrivals 141/141. -/
theorem cell28_arrivals :
    iter 141 505636671745810 = 1 ∧ iter 141 4550730045712289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505636671745810 ↔ P 4550730045712289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 89082280568. -/
theorem cell28_meet : iter 41 505636671745810 = iter 41 4550730045712289 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1937: [0, 5, 8, 9, 10, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2231506 ≠ iter k 20083553 ∧
    iter k 71407378 ≠ iter k 642666401 ∧
    iter k 571485970 ≠ iter k 5143373729 ∧
    iter k 1142877970 ≠ iter k 10285901729 ∧
    iter k 2285072146 ≠ iter k 20565649313 ∧
    iter k 18281688850 ≠ iter k 164535199649 ∧
    iter k 36566232850 ≠ iter k 329096095649 ∧
    iter k 292606471954 ≠ iter k 2633458247585 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1937

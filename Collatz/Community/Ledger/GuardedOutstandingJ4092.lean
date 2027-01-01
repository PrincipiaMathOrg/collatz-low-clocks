set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4092.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4092, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4092 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4092.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4092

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










/-- Cell 0 at j = 4092: u = 0 + 4092*2 = 8184, B = 4714066, arrivals 89/119. -/
theorem cell0_arrivals :
    iter 89 4714066 = 1 ∧ iter 119 42426593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4714066 ↔ P 42426593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 4714066 = iter 118 42426593 := by
  decide +kernel
/-- Cell 1 at j = 4092: u = 1 + 4092*4 = 16369, B = 9428626, arrivals 128/120. -/
theorem cell1_arrivals :
    iter 128 9428626 = 1 ∧ iter 120 84857633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9428626 ↔ P 84857633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9428626 = iter 127 84857633 := by
  decide +kernel
/-- Cell 2 at j = 4092: u = 7 + 4092*8 = 32743, B = 18860050, arrivals 56/91. -/
theorem cell2_arrivals :
    iter 56 18860050 = 1 ∧ iter 91 169740449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18860050 ↔ P 169740449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18860050 ≠ iter k 169740449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4092: u = 11 + 4092*16 = 65483, B = 37718290, arrivals 233/92. -/
theorem cell3_arrivals :
    iter 233 37718290 = 1 ∧ iter 92 339464609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37718290 ↔ P 339464609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37718290 ≠ iter k 339464609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4092: u = 19 + 4092*32 = 130963, B = 75434770, arrivals 204/242. -/
theorem cell4_arrivals :
    iter 204 75434770 = 1 ∧ iter 242 678912929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75434770 ↔ P 678912929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 241, value 2. -/
theorem cell4_meet : iter 241 75434770 = iter 241 678912929 := by
  decide +kernel
/-- Cell 5 at j = 4092: u = 3 + 4092*64 = 261891, B = 150849298, arrivals 262/121. -/
theorem cell5_arrivals :
    iter 262 150849298 = 1 ∧ iter 121 1357643681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150849298 ↔ P 1357643681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 150849298 ≠ iter k 1357643681 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4092: u = 99 + 4092*128 = 523875, B = 301752082, arrivals 133/160. -/
theorem cell6_arrivals :
    iter 133 301752082 = 1 ∧ iter 160 2715768737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301752082 ↔ P 2715768737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 301752082 ≠ iter k 2715768737 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4092: u = 35 + 4092*256 = 1047587, B = 603410194, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 603410194 = 1 ∧ iter 199 5430691745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603410194 ↔ P 5430691745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60409154. -/
theorem cell7_meet : iter 16 603410194 = iter 16 5430691745 := by
  decide +kernel
/-- Cell 8 at j = 4092: u = 419 + 4092*512 = 2095523, B = 1207021330, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 1207021330 = 1 ∧ iter 97 10863191969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207021330 ↔ P 10863191969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 50, value 302780. -/
theorem cell8_meet : iter 50 1207021330 = iter 50 10863191969 := by
  decide +kernel
/-- Cell 9 at j = 4092: u = 675 + 4092*1024 = 4190883, B = 2413948690, arrivals 201/201. -/
theorem cell9_arrivals :
    iter 201 2413948690 = 1 ∧ iter 201 21725538209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2413948690 ↔ P 21725538209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 74, value 172631. -/
theorem cell9_meet : iter 74 2413948690 = iter 74 21725538209 := by
  decide +kernel
/-- Cell 10 at j = 4092: u = 163 + 4092*2048 = 8380579, B = 4827213586, arrivals 126/248. -/
theorem cell10_arrivals :
    iter 126 4827213586 = 1 ∧ iter 248 43444922273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4827213586 ↔ P 43444922273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 247, value 2. -/
theorem cell10_meet : iter 247 4827213586 = iter 247 43444922273 := by
  decide +kernel
/-- Cell 11 at j = 4092: u = 1187 + 4092*4096 = 16762019, B = 9654923026, arrivals 249/127. -/
theorem cell11_arrivals :
    iter 249 9654923026 = 1 ∧ iter 127 86894307233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9654923026 ↔ P 86894307233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 248, value 2. -/
theorem cell11_meet : iter 248 9654923026 = iter 248 86894307233 := by
  decide +kernel
/-- Cell 12 at j = 4092: u = 7331 + 4092*8192 = 33528995, B = 19312701202, arrivals 166/242. -/
theorem cell12_arrivals :
    iter 166 19312701202 = 1 ∧ iter 242 173814310817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19312701202 ↔ P 173814310817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 241, value 2. -/
theorem cell12_meet : iter 241 19312701202 = iter 241 173814310817 := by
  decide +kernel
/-- Cell 13 at j = 4092: u = 3235 + 4092*16384 = 67046563, B = 38618820370, arrivals 205/308. -/
theorem cell13_arrivals :
    iter 205 38618820370 = 1 ∧ iter 308 347569383329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38618820370 ↔ P 347569383329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38618820370 ≠ iter k 347569383329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4092: u = 11427 + 4092*32768 = 134098083, B = 77240495890, arrivals 103/206. -/
theorem cell14_arrivals :
    iter 103 77240495890 = 1 ∧ iter 206 695164463009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77240495890 ↔ P 695164463009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77240495890 ≠ iter k 695164463009 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4092: u = 27811 + 4092*131072 = 536374435, B = 308951674642, arrivals 208/132. -/
theorem cell16_arrivals :
    iter 208 308951674642 = 1 ∧ iter 132 2780565071777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308951674642 ↔ P 2780565071777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 207, value 2. -/
theorem cell16_meet : iter 207 308951674642 = iter 207 2780565071777 := by
  decide +kernel
/-- Cell 17 at j = 4092: u = 224419 + 4092*262144 = 1072917667, B = 618000576274, arrivals 209/201. -/
theorem cell17_arrivals :
    iter 209 618000576274 = 1 ∧ iter 201 5562005186465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618000576274 ↔ P 5562005186465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 618000576274 = iter 208 5562005186465 := by
  decide +kernel
/-- Cell 18 at j = 4092: u = 93347 + 4092*524288 = 2145479843, B = 1235796389650, arrivals 126/210. -/
theorem cell18_arrivals :
    iter 126 1235796389650 = 1 ∧ iter 210 11122167506849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235796389650 ↔ P 11122167506849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 1235796389650 = iter 209 11122167506849 := by
  decide +kernel
/-- Cell 28 at j = 4092: u = 409824419 + 4092*452984832 = 1854023756963, B = 1067917684010770, arrivals 318/253. -/
theorem cell28_arrivals :
    iter 318 1067917684010770 = 1 ∧ iter 253 9611259156096929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067917684010770 ↔ P 9611259156096929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1067917684010770 ≠ iter k 9611259156096929 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4092: [2, 3, 5, 6, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18860050 ≠ iter k 169740449 ∧
    iter k 37718290 ≠ iter k 339464609 ∧
    iter k 150849298 ≠ iter k 1357643681 ∧
    iter k 301752082 ≠ iter k 2715768737 ∧
    iter k 38618820370 ≠ iter k 347569383329 ∧
    iter k 77240495890 ≠ iter k 695164463009 ∧
    iter k 1067917684010770 ≠ iter k 9611259156096929 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4092

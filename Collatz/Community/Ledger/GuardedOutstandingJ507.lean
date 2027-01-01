set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 507.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 507, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 507 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 507.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ507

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










/-- Cell 0 at j = 507: u = 0 + 507*2 = 1014, B = 584146, arrivals 105/100. -/
theorem cell0_arrivals :
    iter 105 584146 = 1 ∧ iter 100 5257313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584146 ↔ P 5257313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 584146 ≠ iter k 5257313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 507: u = 1 + 507*4 = 2029, B = 1168786, arrivals 98/144. -/
theorem cell1_arrivals :
    iter 98 1168786 = 1 ∧ iter 144 10519073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168786 ↔ P 10519073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 143, value 2. -/
theorem cell1_meet : iter 143 1168786 = iter 143 10519073 := by
  decide +kernel
/-- Cell 2 at j = 507: u = 7 + 507*8 = 4063, B = 2340370, arrivals 61/191. -/
theorem cell2_arrivals :
    iter 61 2340370 = 1 ∧ iter 191 21063329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2340370 ↔ P 21063329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 190, value 2. -/
theorem cell2_meet : iter 190 2340370 = iter 190 21063329 := by
  decide +kernel
/-- Cell 3 at j = 507: u = 11 + 507*16 = 8123, B = 4678930, arrivals 103/157. -/
theorem cell3_arrivals :
    iter 103 4678930 = 1 ∧ iter 157 42110369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4678930 ↔ P 42110369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 4678930 = iter 156 42110369 := by
  decide +kernel
/-- Cell 4 at j = 507: u = 19 + 507*32 = 16243, B = 9356050, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 9356050 = 1 ∧ iter 120 84204449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9356050 ↔ P 84204449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 35165. -/
theorem cell4_meet : iter 35 9356050 = iter 35 84204449 := by
  decide +kernel
/-- Cell 5 at j = 507: u = 3 + 507*64 = 32451, B = 18691858, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 18691858 = 1 ∧ iter 105 168226721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18691858 ↔ P 168226721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 67, value 6338. -/
theorem cell5_meet : iter 67 18691858 = iter 67 168226721 := by
  decide +kernel
/-- Cell 6 at j = 507: u = 99 + 507*128 = 64995, B = 37437202, arrivals 92/92. -/
theorem cell6_arrivals :
    iter 92 37437202 = 1 ∧ iter 92 336934817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37437202 ↔ P 336934817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 3001745. -/
theorem cell6_meet : iter 29 37437202 = iter 29 336934817 := by
  decide +kernel
/-- Cell 7 at j = 507: u = 35 + 507*256 = 129827, B = 74780434, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 74780434 = 1 ∧ iter 107 673023905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74780434 ↔ P 673023905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 56850518. -/
theorem cell7_meet : iter 21 74780434 = iter 21 673023905 := by
  decide +kernel
/-- Cell 8 at j = 507: u = 419 + 507*512 = 260003, B = 149761810, arrivals 140/132. -/
theorem cell8_arrivals :
    iter 140 149761810 = 1 ∧ iter 132 1347856289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149761810 ↔ P 1347856289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 139, value 2. -/
theorem cell8_meet : iter 139 149761810 = iter 139 1347856289 := by
  decide +kernel
/-- Cell 9 at j = 507: u = 675 + 507*1024 = 519843, B = 299429650, arrivals 125/125. -/
theorem cell9_arrivals :
    iter 125 299429650 = 1 ∧ iter 125 2694866849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299429650 ↔ P 2694866849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 96, value 911. -/
theorem cell9_meet : iter 96 299429650 = iter 96 2694866849 := by
  decide +kernel
/-- Cell 10 at j = 507: u = 163 + 507*2048 = 1038499, B = 598175506, arrivals 110/110. -/
theorem cell10_arrivals :
    iter 110 598175506 = 1 ∧ iter 110 5383579553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598175506 ↔ P 5383579553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 82, value 1505. -/
theorem cell10_meet : iter 82 598175506 = iter 82 5383579553 := by
  decide +kernel
/-- Cell 11 at j = 507: u = 1187 + 507*4096 = 2077859, B = 1196846866, arrivals 227/111. -/
theorem cell11_arrivals :
    iter 227 1196846866 = 1 ∧ iter 111 10771621793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1196846866 ↔ P 10771621793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 226, value 2. -/
theorem cell11_meet : iter 226 1196846866 = iter 226 10771621793 := by
  decide +kernel
/-- Cell 12 at j = 507: u = 7331 + 507*8192 = 4160675, B = 2396548882, arrivals 128/144. -/
theorem cell12_arrivals :
    iter 128 2396548882 = 1 ∧ iter 144 21568939937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2396548882 ↔ P 21568939937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 143, value 2. -/
theorem cell12_meet : iter 143 2396548882 = iter 143 21568939937 := by
  decide +kernel
/-- Cell 13 at j = 507: u = 3235 + 507*16384 = 8309923, B = 4786515730, arrivals 202/118. -/
theorem cell13_arrivals :
    iter 202 4786515730 = 1 ∧ iter 118 43078641569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4786515730 ↔ P 43078641569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 4786515730 = iter 201 43078641569 := by
  decide +kernel
/-- Cell 14 at j = 507: u = 11427 + 507*32768 = 16624803, B = 9575886610, arrivals 203/198. -/
theorem cell14_arrivals :
    iter 203 9575886610 = 1 ∧ iter 198 86182979489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9575886610 ↔ P 86182979489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9575886610 ≠ iter k 86182979489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 507: u = 27811 + 507*131072 = 66481315, B = 38293237522, arrivals 132/132. -/
theorem cell16_arrivals :
    iter 132 38293237522 = 1 ∧ iter 132 344639137697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38293237522 ↔ P 344639137697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 75811880. -/
theorem cell16_meet : iter 28 38293237522 = iter 28 344639137697 := by
  decide +kernel
/-- Cell 17 at j = 507: u = 224419 + 507*262144 = 133131427, B = 76683702034, arrivals 206/149. -/
theorem cell17_arrivals :
    iter 206 76683702034 = 1 ∧ iter 149 690153318305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76683702034 ↔ P 690153318305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 76683702034 ≠ iter k 690153318305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 507: u = 93347 + 507*524288 = 265907363, B = 153162641170, arrivals 207/180. -/
theorem cell18_arrivals :
    iter 207 153162641170 = 1 ∧ iter 180 1378463770529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153162641170 ↔ P 1378463770529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 153162641170 ≠ iter k 1378463770529 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 507: u = 409824419 + 507*452984832 = 230073134243, B = 132522125324050, arrivals 147/277. -/
theorem cell28_arrivals :
    iter 147 132522125324050 = 1 ∧ iter 277 1192699127916449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132522125324050 ↔ P 1192699127916449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 276, value 2. -/
theorem cell28_meet : iter 276 132522125324050 = iter 276 1192699127916449 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 507: [0, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 584146 ≠ iter k 5257313 ∧
    iter k 9575886610 ≠ iter k 86182979489 ∧
    iter k 76683702034 ≠ iter k 690153318305 ∧
    iter k 153162641170 ≠ iter k 1378463770529 :=
  ⟨cell0_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ507

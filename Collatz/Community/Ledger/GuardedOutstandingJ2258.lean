set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2258.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2258, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2258 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2258.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2258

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










/-- Cell 0 at j = 2258: u = 0 + 2258*2 = 4516, B = 2601298, arrivals 104/188. -/
theorem cell0_arrivals :
    iter 104 2601298 = 1 ∧ iter 188 23411681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2601298 ↔ P 23411681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 187, value 2. -/
theorem cell0_meet : iter 187 2601298 = iter 187 23411681 := by
  decide +kernel
/-- Cell 1 at j = 2258: u = 1 + 2258*4 = 9033, B = 5203090, arrivals 124/86. -/
theorem cell1_arrivals :
    iter 124 5203090 = 1 ∧ iter 86 46827809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5203090 ↔ P 46827809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 5203090 = iter 123 46827809 := by
  decide +kernel
/-- Cell 2 at j = 2258: u = 7 + 2258*8 = 18071, B = 10408978, arrivals 152/163. -/
theorem cell2_arrivals :
    iter 152 10408978 = 1 ∧ iter 163 93680801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10408978 ↔ P 93680801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10408978 ≠ iter k 93680801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2258: u = 11 + 2258*16 = 36139, B = 20816146, arrivals 121/121. -/
theorem cell3_arrivals :
    iter 121 20816146 = 1 ∧ iter 121 187345313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20816146 ↔ P 187345313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 14258693. -/
theorem cell3_meet : iter 37 20816146 = iter 37 187345313 := by
  decide +kernel
/-- Cell 4 at j = 2258: u = 19 + 2258*32 = 72275, B = 41630482, arrivals 92/89. -/
theorem cell4_arrivals :
    iter 92 41630482 = 1 ∧ iter 89 374674337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41630482 ↔ P 374674337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41630482 ≠ iter k 374674337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2258: u = 3 + 2258*64 = 144515, B = 83240722, arrivals 212/120. -/
theorem cell5_arrivals :
    iter 212 83240722 = 1 ∧ iter 120 749166497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83240722 ↔ P 749166497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 211, value 2. -/
theorem cell5_meet : iter 211 83240722 = iter 211 749166497 := by
  decide +kernel
/-- Cell 6 at j = 2258: u = 99 + 2258*128 = 289123, B = 166534930, arrivals 221/167. -/
theorem cell6_arrivals :
    iter 221 166534930 = 1 ∧ iter 167 1498814369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166534930 ↔ P 1498814369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 220, value 2. -/
theorem cell6_meet : iter 220 166534930 = iter 220 1498814369 := by
  decide +kernel
/-- Cell 7 at j = 2258: u = 35 + 2258*256 = 578083, B = 332975890, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 332975890 = 1 ∧ iter 122 2996783009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332975890 ↔ P 2996783009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 60, value 6608. -/
theorem cell7_meet : iter 60 332975890 = iter 60 2996783009 := by
  decide +kernel
/-- Cell 8 at j = 2258: u = 419 + 2258*512 = 1156515, B = 666152722, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 666152722 = 1 ∧ iter 126 5995374497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666152722 ↔ P 5995374497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 112540205. -/
theorem cell8_meet : iter 20 666152722 = iter 20 5995374497 := by
  decide +kernel
/-- Cell 9 at j = 2258: u = 675 + 2258*1024 = 2312867, B = 1332211474, arrivals 127/97. -/
theorem cell9_arrivals :
    iter 127 1332211474 = 1 ∧ iter 97 11989903265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1332211474 ↔ P 11989903265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 126, value 2. -/
theorem cell9_meet : iter 126 1332211474 = iter 126 11989903265 := by
  decide +kernel
/-- Cell 10 at j = 2258: u = 163 + 2258*2048 = 4624547, B = 2663739154, arrivals 114/114. -/
theorem cell10_arrivals :
    iter 114 2663739154 = 1 ∧ iter 114 23973652385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2663739154 ↔ P 23973652385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 63, value 1605476. -/
theorem cell10_meet : iter 63 2663739154 = iter 63 23973652385 := by
  decide +kernel
/-- Cell 11 at j = 2258: u = 1187 + 2258*4096 = 9249955, B = 5327974162, arrivals 126/218. -/
theorem cell11_arrivals :
    iter 126 5327974162 = 1 ∧ iter 218 47951767457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5327974162 ↔ P 47951767457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 217, value 2. -/
theorem cell11_meet : iter 217 5327974162 = iter 217 47951767457 := by
  decide +kernel
/-- Cell 12 at j = 2258: u = 7331 + 2258*8192 = 18504867, B = 10658803474, arrivals 100/219. -/
theorem cell12_arrivals :
    iter 100 10658803474 = 1 ∧ iter 219 95929231265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10658803474 ↔ P 95929231265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10658803474 ≠ iter k 95929231265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2258: u = 3235 + 2258*16384 = 36998307, B = 21311024914, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 21311024914 = 1 ∧ iter 163 191799224225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21311024914 ↔ P 191799224225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 577349009. -/
theorem cell13_meet : iter 48 21311024914 = iter 48 191799224225 := by
  decide +kernel
/-- Cell 14 at j = 2258: u = 11427 + 2258*32768 = 74001571, B = 42624904978, arrivals 118/129. -/
theorem cell14_arrivals :
    iter 118 42624904978 = 1 ∧ iter 129 383624144801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42624904978 ↔ P 383624144801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42624904978 ≠ iter k 383624144801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2258: u = 27811 + 2258*131072 = 295988387, B = 170489310994, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 170489310994 = 1 ∧ iter 150 1534403798945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170489310994 ↔ P 1534403798945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 405493310. -/
theorem cell16_meet : iter 42 170489310994 = iter 42 1534403798945 := by
  decide +kernel
/-- Cell 17 at j = 2258: u = 224419 + 2258*262144 = 592145571, B = 341075848978, arrivals 105/178. -/
theorem cell17_arrivals :
    iter 105 341075848978 = 1 ∧ iter 178 3069682640801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341075848978 ↔ P 3069682640801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 341075848978 ≠ iter k 3069682640801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2258: u = 93347 + 2258*524288 = 1183935651, B = 681946935058, arrivals 141/233. -/
theorem cell18_arrivals :
    iter 141 681946935058 = 1 ∧ iter 233 6137522415521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681946935058 ↔ P 6137522415521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 681946935058 = iter 232 6137522415521 := by
  decide +kernel
/-- Cell 28 at j = 2258: u = 409824419 + 2258*452984832 = 1023249575075, B = 589391755243282, arrivals 298/157. -/
theorem cell28_arrivals :
    iter 298 589391755243282 = 1 ∧ iter 157 5304525797189537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589391755243282 ↔ P 5304525797189537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 589391755243282 ≠ iter k 5304525797189537 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2258: [2, 4, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10408978 ≠ iter k 93680801 ∧
    iter k 41630482 ≠ iter k 374674337 ∧
    iter k 10658803474 ≠ iter k 95929231265 ∧
    iter k 42624904978 ≠ iter k 383624144801 ∧
    iter k 341075848978 ≠ iter k 3069682640801 ∧
    iter k 589391755243282 ≠ iter k 5304525797189537 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2258

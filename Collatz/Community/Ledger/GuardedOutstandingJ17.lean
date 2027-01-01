set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 17.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 17, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 17 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 17.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ17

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









/-- Cell 0 at j = 17: u = 0 + 17*2 = 34, B = 19666, arrivals 35/97. -/
theorem cell0_arrivals :
    iter 35 19666 = 1 ∧ iter 97 176993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19666 ↔ P 176993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 19666 = iter 96 176993 := by
  decide +kernel
/-- Cell 1 at j = 17: u = 1 + 17*4 = 69, B = 39826, arrivals 52/109. -/
theorem cell1_arrivals :
    iter 52 39826 = 1 ∧ iter 109 358433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39826 ↔ P 358433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 39826 ≠ iter k 358433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 17: u = 7 + 17*8 = 143, B = 82450, arrivals 126/64. -/
theorem cell2_arrivals :
    iter 126 82450 = 1 ∧ iter 64 742049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82450 ↔ P 742049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 125, value 2. -/
theorem cell2_meet : iter 125 82450 = iter 125 742049 := by
  decide +kernel
/-- Cell 3 at j = 17: u = 11 + 17*16 = 283, B = 163090, arrivals 62/62. -/
theorem cell3_arrivals :
    iter 62 163090 = 1 ∧ iter 62 1467809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163090 ↔ P 1467809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 173. -/
theorem cell3_meet : iter 40 163090 = iter 40 1467809 := by
  decide +kernel
/-- Cell 4 at j = 17: u = 19 + 17*32 = 563, B = 324370, arrivals 112/63. -/
theorem cell4_arrivals :
    iter 112 324370 = 1 ∧ iter 63 2919329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324370 ↔ P 2919329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 324370 ≠ iter k 2919329 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 17: u = 3 + 17*64 = 1091, B = 628498, arrivals 75/86. -/
theorem cell5_arrivals :
    iter 75 628498 = 1 ∧ iter 86 5656481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628498 ↔ P 5656481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 628498 ≠ iter k 5656481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 17: u = 99 + 17*128 = 2275, B = 1310482, arrivals 84/95. -/
theorem cell6_arrivals :
    iter 84 1310482 = 1 ∧ iter 95 11794337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1310482 ↔ P 11794337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 1310482 ≠ iter k 11794337 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 17: u = 35 + 17*256 = 4387, B = 2526994, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 2526994 = 1 ∧ iter 142 22742945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2526994 ↔ P 22742945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 379478. -/
theorem cell7_meet : iter 17 2526994 = iter 17 22742945 := by
  decide +kernel
/-- Cell 8 at j = 17: u = 419 + 17*512 = 9123, B = 5254930, arrivals 78/143. -/
theorem cell8_arrivals :
    iter 78 5254930 = 1 ∧ iter 143 47294369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5254930 ↔ P 47294369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 5254930 ≠ iter k 47294369 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 17: u = 675 + 17*1024 = 18083, B = 10415890, arrivals 163/163. -/
theorem cell9_arrivals :
    iter 163 10415890 = 1 ∧ iter 163 93743009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10415890 ↔ P 93743009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 6194. -/
theorem cell9_meet : iter 44 10415890 = iter 44 93743009 := by
  decide +kernel
/-- Cell 10 at j = 17: u = 163 + 17*2048 = 34979, B = 20147986, arrivals 107/137. -/
theorem cell10_arrivals :
    iter 107 20147986 = 1 ∧ iter 137 181331873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20147986 ↔ P 181331873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 136, value 2. -/
theorem cell10_meet : iter 136 20147986 = iter 136 181331873 := by
  decide +kernel
/-- Cell 11 at j = 17: u = 1187 + 17*4096 = 70819, B = 40791826, arrivals 65/65. -/
theorem cell11_arrivals :
    iter 65 40791826 = 1 ∧ iter 65 367126433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40791826 ↔ P 367126433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 1226522. -/
theorem cell11_meet : iter 32 40791826 = iter 32 367126433 := by
  decide +kernel
/-- Cell 12 at j = 17: u = 7331 + 17*8192 = 146595, B = 84438802, arrivals 128/128. -/
theorem cell12_arrivals :
    iter 128 84438802 = 1 ∧ iter 128 759949217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84438802 ↔ P 759949217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 20. -/
theorem cell12_meet : iter 122 84438802 = iter 122 759949217 := by
  decide +kernel
/-- Cell 13 at j = 17: u = 3235 + 17*16384 = 281763, B = 162295570, arrivals 121/167. -/
theorem cell13_arrivals :
    iter 121 162295570 = 1 ∧ iter 167 1460660129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162295570 ↔ P 1460660129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 162295570 = iter 166 1460660129 := by
  decide +kernel
/-- Cell 14 at j = 17: u = 11427 + 17*32768 = 568483, B = 327446290, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 327446290 = 1 ∧ iter 144 2947016609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327446290 ↔ P 2947016609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 77, value 26345. -/
theorem cell14_meet : iter 77 327446290 = iter 77 2947016609 := by
  decide +kernel
/-- Cell 16 at j = 17: u = 27811 + 17*131072 = 2256035, B = 1299476242, arrivals 170/151. -/
theorem cell16_arrivals :
    iter 170 1299476242 = 1 ∧ iter 151 11695286177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1299476242 ↔ P 11695286177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 1299476242 ≠ iter k 11695286177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 17: u = 224419 + 17*262144 = 4680867, B = 2696179474, arrivals 198/125. -/
theorem cell17_arrivals :
    iter 198 2696179474 = 1 ∧ iter 125 24265615265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2696179474 ↔ P 24265615265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 2696179474 ≠ iter k 24265615265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 17: u = 93347 + 17*524288 = 9006243, B = 5187596050, arrivals 172/137. -/
theorem cell18_arrivals :
    iter 172 5187596050 = 1 ∧ iter 137 46688364449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5187596050 ↔ P 46688364449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 5187596050 ≠ iter k 46688364449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 17: u = 409824419 + 17*452984832 = 8110566563, B = 4671686340370, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 4671686340370 = 1 ∧ iter 177 42045177063329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4671686340370 ↔ P 42045177063329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 411525209. -/
theorem cell28_meet : iter 42 4671686340370 = iter 42 42045177063329 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 17: [1, 4, 5, 6, 8, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 39826 ≠ iter k 358433 ∧
    iter k 324370 ≠ iter k 2919329 ∧
    iter k 628498 ≠ iter k 5656481 ∧
    iter k 1310482 ≠ iter k 11794337 ∧
    iter k 5254930 ≠ iter k 47294369 ∧
    iter k 1299476242 ≠ iter k 11695286177 ∧
    iter k 2696179474 ≠ iter k 24265615265 ∧
    iter k 5187596050 ≠ iter k 46688364449 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ17

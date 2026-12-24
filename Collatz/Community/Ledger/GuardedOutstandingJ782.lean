set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 782.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 782, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 782 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 782.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ782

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










/-- Cell 0 at j = 782: u = 0 + 782*2 = 1564, B = 900946, arrivals 150/150. -/
theorem cell0_arrivals :
    iter 150 900946 = 1 ∧ iter 150 8108513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900946 ↔ P 8108513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 54, value 10298. -/
theorem cell0_meet : iter 54 900946 = iter 54 8108513 := by
  decide +kernel
/-- Cell 1 at j = 782: u = 1 + 782*4 = 3129, B = 1802386, arrivals 67/67. -/
theorem cell1_arrivals :
    iter 67 1802386 = 1 ∧ iter 67 16221473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1802386 ↔ P 16221473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 20324. -/
theorem cell1_meet : iter 35 1802386 = iter 35 16221473 := by
  decide +kernel
/-- Cell 2 at j = 782: u = 7 + 782*8 = 6263, B = 3607570, arrivals 52/133. -/
theorem cell2_arrivals :
    iter 52 3607570 = 1 ∧ iter 133 32468129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3607570 ↔ P 32468129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3607570 ≠ iter k 32468129 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 782: u = 11 + 782*16 = 12523, B = 7213330, arrivals 88/153. -/
theorem cell3_arrivals :
    iter 88 7213330 = 1 ∧ iter 153 64919969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7213330 ↔ P 64919969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7213330 ≠ iter k 64919969 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 782: u = 19 + 782*32 = 25043, B = 14424850, arrivals 97/181. -/
theorem cell4_arrivals :
    iter 97 14424850 = 1 ∧ iter 181 129823649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14424850 ↔ P 129823649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 180, value 2. -/
theorem cell4_meet : iter 180 14424850 = iter 180 129823649 := by
  decide +kernel
/-- Cell 5 at j = 782: u = 3 + 782*64 = 50051, B = 28829458, arrivals 66/150. -/
theorem cell5_arrivals :
    iter 66 28829458 = 1 ∧ iter 150 259465121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28829458 ↔ P 259465121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 28829458 = iter 149 259465121 := by
  decide +kernel
/-- Cell 6 at j = 782: u = 99 + 782*128 = 100195, B = 57712402, arrivals 67/175. -/
theorem cell6_arrivals :
    iter 67 57712402 = 1 ∧ iter 175 519411617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57712402 ↔ P 519411617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 57712402 = iter 174 519411617 := by
  decide +kernel
/-- Cell 7 at j = 782: u = 35 + 782*256 = 200227, B = 115330834, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 115330834 = 1 ∧ iter 100 1037977505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115330834 ↔ P 1037977505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 12329759. -/
theorem cell7_meet : iter 27 115330834 = iter 27 1037977505 := by
  decide +kernel
/-- Cell 8 at j = 782: u = 419 + 782*512 = 400803, B = 230862610, arrivals 177/177. -/
theorem cell8_arrivals :
    iter 177 230862610 = 1 ∧ iter 177 2077763489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230862610 ↔ P 2077763489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 26001371. -/
theorem cell8_meet : iter 19 230862610 = iter 19 2077763489 := by
  decide +kernel
/-- Cell 9 at j = 782: u = 675 + 782*1024 = 801443, B = 461631250, arrivals 186/186. -/
theorem cell9_arrivals :
    iter 186 461631250 = 1 ∧ iter 186 4154681249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461631250 ↔ P 4154681249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 59, value 1483904. -/
theorem cell9_meet : iter 59 461631250 = iter 59 4154681249 := by
  decide +kernel
/-- Cell 10 at j = 782: u = 163 + 782*2048 = 1601699, B = 922578706, arrivals 87/141. -/
theorem cell10_arrivals :
    iter 87 922578706 = 1 ∧ iter 141 8303208353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922578706 ↔ P 8303208353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 140, value 2. -/
theorem cell10_meet : iter 140 922578706 = iter 140 8303208353 := by
  decide +kernel
/-- Cell 11 at j = 782: u = 1187 + 782*4096 = 3204259, B = 1845653266, arrivals 142/107. -/
theorem cell11_arrivals :
    iter 142 1845653266 = 1 ∧ iter 107 16610879393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1845653266 ↔ P 16610879393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1845653266 ≠ iter k 16610879393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 782: u = 7331 + 782*8192 = 6413475, B = 3694161682, arrivals 62/189. -/
theorem cell12_arrivals :
    iter 62 3694161682 = 1 ∧ iter 189 33247455137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3694161682 ↔ P 33247455137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3694161682 ≠ iter k 33247455137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 782: u = 3235 + 782*16384 = 12815523, B = 7381741330, arrivals 163/190. -/
theorem cell13_arrivals :
    iter 163 7381741330 = 1 ∧ iter 190 66435671969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7381741330 ↔ P 66435671969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7381741330 ≠ iter k 66435671969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 782: u = 11427 + 782*32768 = 25636003, B = 14766337810, arrivals 137/248. -/
theorem cell14_arrivals :
    iter 137 14766337810 = 1 ∧ iter 248 132897040289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14766337810 ↔ P 132897040289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14766337810 ≠ iter k 132897040289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 782: u = 27811 + 782*131072 = 102526115, B = 59055042322, arrivals 166/177. -/
theorem cell16_arrivals :
    iter 166 59055042322 = 1 ∧ iter 177 531495380897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59055042322 ↔ P 531495380897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 59055042322 ≠ iter k 531495380897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 782: u = 224419 + 782*262144 = 205221027, B = 118207311634, arrivals 67/162. -/
theorem cell17_arrivals :
    iter 67 118207311634 = 1 ∧ iter 162 1063865804705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118207311634 ↔ P 1063865804705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 118207311634 ≠ iter k 1063865804705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 782: u = 93347 + 782*524288 = 410086563, B = 236209860370, arrivals 163/168. -/
theorem cell18_arrivals :
    iter 163 236209860370 = 1 ∧ iter 168 2125888743329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236209860370 ↔ P 2125888743329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 236209860370 ≠ iter k 2125888743329 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 782: u = 409824419 + 782*452984832 = 354643963043, B = 204274922712850, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 204274922712850 = 1 ∧ iter 238 1838474304415649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204274922712850 ↔ P 1838474304415649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 129706107266. -/
theorem cell28_meet : iter 55 204274922712850 = iter 55 1838474304415649 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 782: [2, 3, 11, 12, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3607570 ≠ iter k 32468129 ∧
    iter k 7213330 ≠ iter k 64919969 ∧
    iter k 1845653266 ≠ iter k 16610879393 ∧
    iter k 3694161682 ≠ iter k 33247455137 ∧
    iter k 7381741330 ≠ iter k 66435671969 ∧
    iter k 14766337810 ≠ iter k 132897040289 ∧
    iter k 59055042322 ≠ iter k 531495380897 ∧
    iter k 118207311634 ≠ iter k 1063865804705 ∧
    iter k 236209860370 ≠ iter k 2125888743329 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ782

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2942.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2942, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2942 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2942.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2942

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










/-- Cell 0 at j = 2942: u = 0 + 2942*2 = 5884, B = 3389266, arrivals 163/106. -/
theorem cell0_arrivals :
    iter 163 3389266 = 1 ∧ iter 106 30503393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3389266 ↔ P 30503393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3389266 ≠ iter k 30503393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2942: u = 1 + 2942*4 = 11769, B = 6779026, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 6779026 = 1 ∧ iter 75 61011233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6779026 ↔ P 61011233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 322103. -/
theorem cell1_meet : iter 25 6779026 = iter 25 61011233 := by
  decide +kernel
/-- Cell 2 at j = 2942: u = 7 + 2942*8 = 23543, B = 13560850, arrivals 165/165. -/
theorem cell2_arrivals :
    iter 165 13560850 = 1 ∧ iter 165 122047649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13560850 ↔ P 122047649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 47. -/
theorem cell2_meet : iter 99 13560850 = iter 99 122047649 := by
  decide +kernel
/-- Cell 3 at j = 2942: u = 11 + 2942*16 = 47083, B = 27119890, arrivals 101/109. -/
theorem cell3_arrivals :
    iter 101 27119890 = 1 ∧ iter 109 244079009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27119890 ↔ P 244079009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 2. -/
theorem cell3_meet : iter 108 27119890 = iter 108 244079009 := by
  decide +kernel
/-- Cell 4 at j = 2942: u = 19 + 2942*32 = 94163, B = 54237970, arrivals 167/167. -/
theorem cell4_arrivals :
    iter 167 54237970 = 1 ∧ iter 167 488141729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54237970 ↔ P 488141729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 101, value 47. -/
theorem cell4_meet : iter 101 54237970 = iter 101 488141729 := by
  decide +kernel
/-- Cell 5 at j = 2942: u = 3 + 2942*64 = 188291, B = 108455698, arrivals 168/111. -/
theorem cell5_arrivals :
    iter 168 108455698 = 1 ∧ iter 111 976101281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108455698 ↔ P 976101281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108455698 ≠ iter k 976101281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2942: u = 99 + 2942*128 = 376675, B = 216964882, arrivals 169/226. -/
theorem cell6_arrivals :
    iter 169 216964882 = 1 ∧ iter 226 1952683937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216964882 ↔ P 1952683937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 216964882 ≠ iter k 1952683937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2942: u = 35 + 2942*256 = 753187, B = 433835794, arrivals 67/170. -/
theorem cell7_arrivals :
    iter 67 433835794 = 1 ∧ iter 170 3904522145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433835794 ↔ P 3904522145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 433835794 ≠ iter k 3904522145 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2942: u = 419 + 2942*512 = 1506723, B = 867872530, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 867872530 = 1 ∧ iter 171 7810852769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867872530 ↔ P 7810852769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 97745906. -/
theorem cell8_meet : iter 19 867872530 = iter 19 7810852769 := by
  decide +kernel
/-- Cell 9 at j = 2942: u = 675 + 2942*1024 = 3013283, B = 1735651090, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1735651090 = 1 ∧ iter 115 15620859809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1735651090 ↔ P 15620859809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 72, value 2045. -/
theorem cell9_meet : iter 72 1735651090 = iter 72 15620859809 := by
  decide +kernel
/-- Cell 10 at j = 2942: u = 163 + 2942*2048 = 6025379, B = 3470618386, arrivals 154/173. -/
theorem cell10_arrivals :
    iter 154 3470618386 = 1 ∧ iter 173 31235565473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3470618386 ↔ P 31235565473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3470618386 ≠ iter k 31235565473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2942: u = 1187 + 2942*4096 = 12051619, B = 6941732626, arrivals 85/174. -/
theorem cell11_arrivals :
    iter 85 6941732626 = 1 ∧ iter 174 62475593633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6941732626 ↔ P 62475593633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6941732626 ≠ iter k 62475593633 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2942: u = 7331 + 2942*8192 = 24108195, B = 13886320402, arrivals 137/175. -/
theorem cell12_arrivals :
    iter 137 13886320402 = 1 ∧ iter 175 124976883617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13886320402 ↔ P 124976883617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 13886320402 = iter 174 124976883617 := by
  decide +kernel
/-- Cell 13 at j = 2942: u = 3235 + 2942*16384 = 48204963, B = 27766058770, arrivals 176/241. -/
theorem cell13_arrivals :
    iter 176 27766058770 = 1 ∧ iter 241 249894528929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27766058770 ↔ P 249894528929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27766058770 ≠ iter k 249894528929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2942: u = 11427 + 2942*32768 = 96414883, B = 55534972690, arrivals 177/204. -/
theorem cell14_arrivals :
    iter 177 55534972690 = 1 ∧ iter 204 499814754209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55534972690 ↔ P 499814754209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55534972690 ≠ iter k 499814754209 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2942: u = 27811 + 2942*131072 = 385641635, B = 222129581842, arrivals 160/282. -/
theorem cell16_arrivals :
    iter 160 222129581842 = 1 ∧ iter 282 1999166236577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222129581842 ↔ P 1999166236577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 281, value 2. -/
theorem cell16_meet : iter 281 222129581842 = iter 281 1999166236577 := by
  decide +kernel
/-- Cell 17 at j = 2942: u = 224419 + 2942*262144 = 771452067, B = 444356390674, arrivals 218/218. -/
theorem cell17_arrivals :
    iter 218 444356390674 = 1 ∧ iter 218 3999207516065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444356390674 ↔ P 3999207516065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 9578. -/
theorem cell17_meet : iter 138 444356390674 = iter 138 3999207516065 := by
  decide +kernel
/-- Cell 18 at j = 2942: u = 93347 + 2942*524288 = 1542548643, B = 888508018450, arrivals 162/162. -/
theorem cell18_arrivals :
    iter 162 888508018450 = 1 ∧ iter 162 7996572166049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888508018450 ↔ P 7996572166049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 2091863. -/
theorem cell18_meet : iter 71 888508018450 = iter 71 7996572166049 := by
  decide +kernel
/-- Cell 28 at j = 2942: u = 409824419 + 2942*452984832 = 1333091200163, B = 767860531293970, arrivals 270/270. -/
theorem cell28_arrivals :
    iter 270 767860531293970 = 1 ∧ iter 270 6910744781645729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767860531293970 ↔ P 6910744781645729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 83, value 8687311679. -/
theorem cell28_meet : iter 83 767860531293970 = iter 83 6910744781645729 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2942: [0, 5, 6, 7, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3389266 ≠ iter k 30503393 ∧
    iter k 108455698 ≠ iter k 976101281 ∧
    iter k 216964882 ≠ iter k 1952683937 ∧
    iter k 433835794 ≠ iter k 3904522145 ∧
    iter k 3470618386 ≠ iter k 31235565473 ∧
    iter k 6941732626 ≠ iter k 62475593633 ∧
    iter k 27766058770 ≠ iter k 249894528929 ∧
    iter k 55534972690 ≠ iter k 499814754209 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2942

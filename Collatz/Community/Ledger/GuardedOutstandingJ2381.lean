set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2381.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2381, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2381 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2381.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2381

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










/-- Cell 0 at j = 2381: u = 0 + 2381*2 = 4762, B = 2742994, arrivals 93/142. -/
theorem cell0_arrivals :
    iter 93 2742994 = 1 ∧ iter 142 24686945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2742994 ↔ P 24686945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2742994 ≠ iter k 24686945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2381: u = 1 + 2381*4 = 9525, B = 5486482, arrivals 94/97. -/
theorem cell1_arrivals :
    iter 94 5486482 = 1 ∧ iter 97 49378337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5486482 ↔ P 49378337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5486482 ≠ iter k 49378337 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2381: u = 7 + 2381*8 = 19055, B = 10975762, arrivals 133/171. -/
theorem cell2_arrivals :
    iter 133 10975762 = 1 ∧ iter 171 98781857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10975762 ↔ P 98781857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 170, value 2. -/
theorem cell2_meet : iter 170 10975762 = iter 170 98781857 := by
  decide +kernel
/-- Cell 3 at j = 2381: u = 11 + 2381*16 = 38107, B = 21949714, arrivals 96/80. -/
theorem cell3_arrivals :
    iter 96 21949714 = 1 ∧ iter 80 197547425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21949714 ↔ P 197547425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 95, value 2. -/
theorem cell3_meet : iter 95 21949714 = iter 95 197547425 := by
  decide +kernel
/-- Cell 4 at j = 2381: u = 19 + 2381*32 = 76211, B = 43897618, arrivals 162/81. -/
theorem cell4_arrivals :
    iter 162 43897618 = 1 ∧ iter 81 395078561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43897618 ↔ P 395078561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43897618 ≠ iter k 395078561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2381: u = 3 + 2381*64 = 152387, B = 87774994, arrivals 147/117. -/
theorem cell5_arrivals :
    iter 147 87774994 = 1 ∧ iter 117 789974945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87774994 ↔ P 789974945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 87774994 = iter 146 789974945 := by
  decide +kernel
/-- Cell 6 at j = 2381: u = 99 + 2381*128 = 304867, B = 175603474, arrivals 156/145. -/
theorem cell6_arrivals :
    iter 156 175603474 = 1 ∧ iter 145 1580431265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175603474 ↔ P 1580431265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 175603474 ≠ iter k 1580431265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2381: u = 35 + 2381*256 = 609571, B = 351112978, arrivals 149/100. -/
theorem cell7_arrivals :
    iter 149 351112978 = 1 ∧ iter 100 3160016801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351112978 ↔ P 3160016801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 351112978 ≠ iter k 3160016801 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2381: u = 419 + 2381*512 = 1219491, B = 702426898, arrivals 101/147. -/
theorem cell8_arrivals :
    iter 101 702426898 = 1 ∧ iter 147 6321842081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702426898 ↔ P 6321842081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 146, value 2. -/
theorem cell8_meet : iter 146 702426898 = iter 146 6321842081 := by
  decide +kernel
/-- Cell 9 at j = 2381: u = 675 + 2381*1024 = 2438819, B = 1404759826, arrivals 140/121. -/
theorem cell9_arrivals :
    iter 140 1404759826 = 1 ∧ iter 121 12642838433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1404759826 ↔ P 12642838433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1404759826 ≠ iter k 12642838433 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2381: u = 163 + 2381*2048 = 4876451, B = 2808835858, arrivals 133/160. -/
theorem cell10_arrivals :
    iter 133 2808835858 = 1 ∧ iter 160 25279522721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2808835858 ↔ P 25279522721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2808835858 ≠ iter k 25279522721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2381: u = 1187 + 2381*4096 = 9753763, B = 5618167570, arrivals 180/207. -/
theorem cell11_arrivals :
    iter 180 5618167570 = 1 ∧ iter 207 50563508129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5618167570 ↔ P 50563508129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5618167570 ≠ iter k 50563508129 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2381: u = 7331 + 2381*8192 = 19512483, B = 11239190290, arrivals 151/219. -/
theorem cell12_arrivals :
    iter 151 11239190290 = 1 ∧ iter 219 101152712609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11239190290 ↔ P 101152712609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 218, value 2. -/
theorem cell12_meet : iter 218 11239190290 = iter 218 101152712609 := by
  decide +kernel
/-- Cell 13 at j = 2381: u = 3235 + 2381*16384 = 39013539, B = 22471798546, arrivals 163/144. -/
theorem cell13_arrivals :
    iter 163 22471798546 = 1 ∧ iter 144 202246186913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22471798546 ↔ P 202246186913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22471798546 ≠ iter k 202246186913 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2381: u = 11427 + 2381*32768 = 78032035, B = 44946452242, arrivals 210/210. -/
theorem cell14_arrivals :
    iter 210 44946452242 = 1 ∧ iter 210 404518070177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44946452242 ↔ P 404518070177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 443. -/
theorem cell14_meet : iter 174 44946452242 = iter 174 404518070177 := by
  decide +kernel
/-- Cell 16 at j = 2381: u = 27811 + 2381*131072 = 312110243, B = 179775500050, arrivals 166/155. -/
theorem cell16_arrivals :
    iter 166 179775500050 = 1 ∧ iter 155 1617979500449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179775500050 ↔ P 1617979500449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 179775500050 ≠ iter k 1617979500449 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2381: u = 224419 + 2381*262144 = 624389283, B = 359648227090, arrivals 156/232. -/
theorem cell17_arrivals :
    iter 156 359648227090 = 1 ∧ iter 232 3236834043809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359648227090 ↔ P 3236834043809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 231, value 2. -/
theorem cell17_meet : iter 231 359648227090 = iter 231 3236834043809 := by
  decide +kernel
/-- Cell 18 at j = 2381: u = 93347 + 2381*524288 = 1248423075, B = 719091691282, arrivals 130/176. -/
theorem cell18_arrivals :
    iter 130 719091691282 = 1 ∧ iter 176 6471825221537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719091691282 ↔ P 6471825221537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 2. -/
theorem cell18_meet : iter 175 719091691282 = iter 175 6471825221537 := by
  decide +kernel
/-- Cell 28 at j = 2381: u = 409824419 + 2381*452984832 = 1078966709411, B = 621484824620818, arrivals 265/265. -/
theorem cell28_arrivals :
    iter 265 621484824620818 = 1 ∧ iter 265 5593363421587361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621484824620818 ↔ P 5593363421587361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 119, value 118920737. -/
theorem cell28_meet : iter 119 621484824620818 = iter 119 5593363421587361 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2381: [0, 1, 4, 6, 7, 9, 10, 11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2742994 ≠ iter k 24686945 ∧
    iter k 5486482 ≠ iter k 49378337 ∧
    iter k 43897618 ≠ iter k 395078561 ∧
    iter k 175603474 ≠ iter k 1580431265 ∧
    iter k 351112978 ≠ iter k 3160016801 ∧
    iter k 1404759826 ≠ iter k 12642838433 ∧
    iter k 2808835858 ≠ iter k 25279522721 ∧
    iter k 5618167570 ≠ iter k 50563508129 ∧
    iter k 22471798546 ≠ iter k 202246186913 ∧
    iter k 179775500050 ≠ iter k 1617979500449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2381

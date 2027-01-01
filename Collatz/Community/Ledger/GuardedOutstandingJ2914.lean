set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2914.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2914, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2914 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2914.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2914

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










/-- Cell 0 at j = 2914: u = 0 + 2914*2 = 5828, B = 3357010, arrivals 90/163. -/
theorem cell0_arrivals :
    iter 90 3357010 = 1 ∧ iter 163 30213089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3357010 ↔ P 30213089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3357010 ≠ iter k 30213089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2914: u = 1 + 2914*4 = 11657, B = 6714514, arrivals 107/164. -/
theorem cell1_arrivals :
    iter 107 6714514 = 1 ∧ iter 164 60430625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6714514 ↔ P 60430625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6714514 ≠ iter k 60430625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2914: u = 7 + 2914*8 = 23319, B = 13431826, arrivals 165/108. -/
theorem cell2_arrivals :
    iter 165 13431826 = 1 ∧ iter 108 120886433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13431826 ↔ P 120886433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13431826 ≠ iter k 120886433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2914: u = 11 + 2914*16 = 46635, B = 26861842, arrivals 166/109. -/
theorem cell3_arrivals :
    iter 166 26861842 = 1 ∧ iter 109 241756577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26861842 ↔ P 241756577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26861842 ≠ iter k 241756577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2914: u = 19 + 2914*32 = 93267, B = 53721874, arrivals 167/129. -/
theorem cell4_arrivals :
    iter 167 53721874 = 1 ∧ iter 129 483496865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53721874 ↔ P 483496865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 53721874 = iter 166 483496865 := by
  decide +kernel
/-- Cell 5 at j = 2914: u = 3 + 2914*64 = 186499, B = 107423506, arrivals 122/168. -/
theorem cell5_arrivals :
    iter 122 107423506 = 1 ∧ iter 168 966811553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107423506 ↔ P 966811553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 107423506 = iter 167 966811553 := by
  decide +kernel
/-- Cell 6 at j = 2914: u = 99 + 2914*128 = 373091, B = 214900498, arrivals 112/150. -/
theorem cell6_arrivals :
    iter 112 214900498 = 1 ∧ iter 150 1934104481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214900498 ↔ P 1934104481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 214900498 = iter 149 1934104481 := by
  decide +kernel
/-- Cell 7 at j = 2914: u = 35 + 2914*256 = 746019, B = 429707026, arrivals 143/170. -/
theorem cell7_arrivals :
    iter 143 429707026 = 1 ∧ iter 170 3867363233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429707026 ↔ P 3867363233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 429707026 ≠ iter k 3867363233 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2914: u = 419 + 2914*512 = 1492387, B = 859614994, arrivals 144/171. -/
theorem cell8_arrivals :
    iter 144 859614994 = 1 ∧ iter 171 7736534945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859614994 ↔ P 7736534945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 859614994 ≠ iter k 7736534945 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2914: u = 675 + 2914*1024 = 2984611, B = 1719136018, arrivals 237/237. -/
theorem cell9_arrivals :
    iter 237 1719136018 = 1 ∧ iter 237 15472224161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1719136018 ↔ P 15472224161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 15524696. -/
theorem cell9_meet : iter 48 1719136018 = iter 48 15472224161 := by
  decide +kernel
/-- Cell 10 at j = 2914: u = 163 + 2914*2048 = 5968035, B = 3437588242, arrivals 89/168. -/
theorem cell10_arrivals :
    iter 89 3437588242 = 1 ∧ iter 168 30938294177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3437588242 ↔ P 30938294177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3437588242 ≠ iter k 30938294177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2914: u = 1187 + 2914*4096 = 11936931, B = 6875672338, arrivals 174/231. -/
theorem cell11_arrivals :
    iter 174 6875672338 = 1 ∧ iter 231 61881051041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6875672338 ↔ P 61881051041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6875672338 ≠ iter k 61881051041 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2914: u = 7331 + 2914*8192 = 23878819, B = 13754199826, arrivals 118/118. -/
theorem cell12_arrivals :
    iter 118 13754199826 = 1 ∧ iter 118 123787798433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13754199826 ↔ P 123787798433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 19190. -/
theorem cell12_meet : iter 67 13754199826 = iter 67 123787798433 := by
  decide +kernel
/-- Cell 13 at j = 2914: u = 3235 + 2914*16384 = 47746211, B = 27501817618, arrivals 149/176. -/
theorem cell13_arrivals :
    iter 149 27501817618 = 1 ∧ iter 176 247516358561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27501817618 ↔ P 247516358561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27501817618 ≠ iter k 247516358561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2914: u = 11427 + 2914*32768 = 95497379, B = 55006490386, arrivals 196/196. -/
theorem cell14_arrivals :
    iter 196 55006490386 = 1 ∧ iter 196 495058413473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55006490386 ↔ P 495058413473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 116687. -/
theorem cell14_meet : iter 87 55006490386 = iter 87 495058413473 := by
  decide +kernel
/-- Cell 16 at j = 2914: u = 27811 + 2914*131072 = 381971619, B = 220015652626, arrivals 263/263. -/
theorem cell16_arrivals :
    iter 263 220015652626 = 1 ∧ iter 263 1980140873633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220015652626 ↔ P 1980140873633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 155048060. -/
theorem cell16_meet : iter 39 220015652626 = iter 39 1980140873633 := by
  decide +kernel
/-- Cell 17 at j = 2914: u = 224419 + 2914*262144 = 764112035, B = 440128532242, arrivals 115/310. -/
theorem cell17_arrivals :
    iter 115 440128532242 = 1 ∧ iter 310 3961156790177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440128532242 ↔ P 3961156790177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 440128532242 ≠ iter k 3961156790177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2914: u = 93347 + 2914*524288 = 1527868579, B = 880052301586, arrivals 127/181. -/
theorem cell18_arrivals :
    iter 127 880052301586 = 1 ∧ iter 181 7920470714273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880052301586 ↔ P 7920470714273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 880052301586 = iter 180 7920470714273 := by
  decide +kernel
/-- Cell 28 at j = 2914: u = 409824419 + 2914*452984832 = 1320407624867, B = 760554791923474, arrivals 297/265. -/
theorem cell28_arrivals :
    iter 297 760554791923474 = 1 ∧ iter 265 6844993127311265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760554791923474 ↔ P 6844993127311265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 296, value 2. -/
theorem cell28_meet : iter 296 760554791923474 = iter 296 6844993127311265 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2914: [0, 1, 2, 3, 7, 8, 10, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3357010 ≠ iter k 30213089 ∧
    iter k 6714514 ≠ iter k 60430625 ∧
    iter k 13431826 ≠ iter k 120886433 ∧
    iter k 26861842 ≠ iter k 241756577 ∧
    iter k 429707026 ≠ iter k 3867363233 ∧
    iter k 859614994 ≠ iter k 7736534945 ∧
    iter k 3437588242 ≠ iter k 30938294177 ∧
    iter k 6875672338 ≠ iter k 61881051041 ∧
    iter k 27501817618 ≠ iter k 247516358561 ∧
    iter k 440128532242 ≠ iter k 3961156790177 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2914

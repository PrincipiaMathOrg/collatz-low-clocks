set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3007.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3007, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3007 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3007.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3007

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










/-- Cell 0 at j = 3007: u = 0 + 3007*2 = 6014, B = 3464146, arrivals 125/125. -/
theorem cell0_arrivals :
    iter 125 3464146 = 1 ∧ iter 125 31177313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3464146 ↔ P 31177313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 35, value 39062. -/
theorem cell0_meet : iter 35 3464146 = iter 35 31177313 := by
  decide +kernel
/-- Cell 1 at j = 3007: u = 1 + 3007*4 = 12029, B = 6928786, arrivals 53/145. -/
theorem cell1_arrivals :
    iter 53 6928786 = 1 ∧ iter 145 62359073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6928786 ↔ P 62359073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 6928786 = iter 144 62359073 := by
  decide +kernel
/-- Cell 2 at j = 3007: u = 7 + 3007*8 = 24063, B = 13860370, arrivals 146/70. -/
theorem cell2_arrivals :
    iter 146 13860370 = 1 ∧ iter 70 124743329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13860370 ↔ P 124743329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13860370 = iter 145 124743329 := by
  decide +kernel
/-- Cell 3 at j = 3007: u = 11 + 3007*16 = 48123, B = 27718930, arrivals 109/166. -/
theorem cell3_arrivals :
    iter 109 27718930 = 1 ∧ iter 166 249470369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27718930 ↔ P 249470369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27718930 ≠ iter k 249470369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3007: u = 19 + 3007*32 = 96243, B = 55436050, arrivals 110/213. -/
theorem cell4_arrivals :
    iter 110 55436050 = 1 ∧ iter 213 498924449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55436050 ↔ P 498924449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55436050 ≠ iter k 498924449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3007: u = 3 + 3007*64 = 192451, B = 110851858, arrivals 214/157. -/
theorem cell5_arrivals :
    iter 214 110851858 = 1 ∧ iter 157 997666721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110851858 ↔ P 997666721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 110851858 ≠ iter k 997666721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3007: u = 99 + 3007*128 = 384995, B = 221757202, arrivals 112/158. -/
theorem cell6_arrivals :
    iter 112 221757202 = 1 ∧ iter 158 1995814817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221757202 ↔ P 1995814817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 221757202 = iter 157 1995814817 := by
  decide +kernel
/-- Cell 7 at j = 3007: u = 35 + 3007*256 = 769827, B = 443420434, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 443420434 = 1 ∧ iter 132 3990783905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443420434 ↔ P 3990783905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 99882254. -/
theorem cell7_meet : iter 18 443420434 = iter 18 3990783905 := by
  decide +kernel
/-- Cell 8 at j = 3007: u = 419 + 3007*512 = 1540003, B = 887041810, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 887041810 = 1 ∧ iter 171 7983376289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887041810 ↔ P 7983376289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 49, value 4005227. -/
theorem cell8_meet : iter 49 887041810 = iter 49 7983376289 := by
  decide +kernel
/-- Cell 9 at j = 3007: u = 675 + 3007*1024 = 3079843, B = 1773989650, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1773989650 = 1 ∧ iter 153 15965906849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1773989650 ↔ P 15965906849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 111251. -/
theorem cell9_meet : iter 52 1773989650 = iter 52 15965906849 := by
  decide +kernel
/-- Cell 10 at j = 3007: u = 163 + 3007*2048 = 6158499, B = 3547295506, arrivals 219/257. -/
theorem cell10_arrivals :
    iter 219 3547295506 = 1 ∧ iter 257 31925659553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3547295506 ↔ P 31925659553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 256, value 2. -/
theorem cell10_meet : iter 256 3547295506 = iter 256 31925659553 := by
  decide +kernel
/-- Cell 11 at j = 3007: u = 1187 + 3007*4096 = 12317859, B = 7095086866, arrivals 182/117. -/
theorem cell11_arrivals :
    iter 182 7095086866 = 1 ∧ iter 117 63855781793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7095086866 ↔ P 63855781793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7095086866 ≠ iter k 63855781793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3007: u = 7331 + 3007*8192 = 24640675, B = 14193028882, arrivals 156/240. -/
theorem cell12_arrivals :
    iter 156 14193028882 = 1 ∧ iter 240 127737259937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14193028882 ↔ P 127737259937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 239, value 2. -/
theorem cell12_meet : iter 239 14193028882 = iter 239 127737259937 := by
  decide +kernel
/-- Cell 13 at j = 3007: u = 3235 + 3007*16384 = 49269923, B = 28379475730, arrivals 149/184. -/
theorem cell13_arrivals :
    iter 149 28379475730 = 1 ∧ iter 184 255415281569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28379475730 ↔ P 255415281569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28379475730 ≠ iter k 255415281569 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3007: u = 11427 + 3007*32768 = 98544803, B = 56761806610, arrivals 158/234. -/
theorem cell14_arrivals :
    iter 158 56761806610 = 1 ∧ iter 234 510856259489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56761806610 ↔ P 510856259489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 56761806610 = iter 233 510856259489 := by
  decide +kernel
/-- Cell 16 at j = 3007: u = 27811 + 3007*131072 = 394161315, B = 227036917522, arrivals 133/187. -/
theorem cell16_arrivals :
    iter 133 227036917522 = 1 ∧ iter 187 2043332257697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227036917522 ↔ P 2043332257697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 186, value 2. -/
theorem cell16_meet : iter 186 227036917522 = iter 186 2043332257697 := by
  decide +kernel
/-- Cell 17 at j = 3007: u = 224419 + 3007*262144 = 788491427, B = 454171062034, arrivals 253/253. -/
theorem cell17_arrivals :
    iter 253 454171062034 = 1 ∧ iter 253 4087539558305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454171062034 ↔ P 4087539558305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 57, value 2670185. -/
theorem cell17_meet : iter 57 454171062034 = iter 57 4087539558305 := by
  decide +kernel
/-- Cell 18 at j = 3007: u = 93347 + 3007*524288 = 1576627363, B = 908137361170, arrivals 124/154. -/
theorem cell18_arrivals :
    iter 124 908137361170 = 1 ∧ iter 154 8173236250529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908137361170 ↔ P 8173236250529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 153, value 2. -/
theorem cell18_meet : iter 153 908137361170 = iter 153 8173236250529 := by
  decide +kernel
/-- Cell 28 at j = 3007: u = 409824419 + 3007*452984832 = 1362535214243, B = 784820283404050, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 784820283404050 = 1 ∧ iter 194 7063382550636449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784820283404050 ↔ P 7063382550636449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 138268414037. -/
theorem cell28_meet : iter 41 784820283404050 = iter 41 7063382550636449 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3007: [3, 4, 5, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27718930 ≠ iter k 249470369 ∧
    iter k 55436050 ≠ iter k 498924449 ∧
    iter k 110851858 ≠ iter k 997666721 ∧
    iter k 7095086866 ≠ iter k 63855781793 ∧
    iter k 28379475730 ≠ iter k 255415281569 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3007

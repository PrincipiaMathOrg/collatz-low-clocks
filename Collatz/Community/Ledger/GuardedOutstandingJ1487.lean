set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1487.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1487, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1487 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1487.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1487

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










/-- Cell 0 at j = 1487: u = 0 + 1487*2 = 2974, B = 1713106, arrivals 143/108. -/
theorem cell0_arrivals :
    iter 143 1713106 = 1 ∧ iter 108 15417953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1713106 ↔ P 15417953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1713106 ≠ iter k 15417953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1487: u = 1 + 1487*4 = 5949, B = 3426706, arrivals 87/144. -/
theorem cell1_arrivals :
    iter 87 3426706 = 1 ∧ iter 144 30840353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3426706 ↔ P 30840353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3426706 ≠ iter k 30840353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1487: u = 7 + 1487*8 = 11903, B = 6856210, arrivals 88/88. -/
theorem cell2_arrivals :
    iter 88 6856210 = 1 ∧ iter 88 61705889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6856210 ↔ P 61705889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 23, value 434360. -/
theorem cell2_meet : iter 23 6856210 = iter 23 61705889 := by
  decide +kernel
/-- Cell 3 at j = 1487: u = 11 + 1487*16 = 23803, B = 13710610, arrivals 165/146. -/
theorem cell3_arrivals :
    iter 165 13710610 = 1 ∧ iter 146 123395489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13710610 ↔ P 123395489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13710610 ≠ iter k 123395489 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1487: u = 19 + 1487*32 = 47603, B = 27419410, arrivals 147/128. -/
theorem cell4_arrivals :
    iter 147 27419410 = 1 ∧ iter 128 246774689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27419410 ↔ P 246774689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27419410 ≠ iter k 246774689 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1487: u = 3 + 1487*64 = 95171, B = 54818578, arrivals 110/251. -/
theorem cell5_arrivals :
    iter 110 54818578 = 1 ∧ iter 251 493367201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54818578 ↔ P 493367201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 54818578 ≠ iter k 493367201 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1487: u = 99 + 1487*128 = 190435, B = 109690642, arrivals 168/60. -/
theorem cell6_arrivals :
    iter 168 109690642 = 1 ∧ iter 60 987215777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109690642 ↔ P 987215777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 167, value 2. -/
theorem cell6_meet : iter 167 109690642 = iter 167 987215777 := by
  decide +kernel
/-- Cell 7 at j = 1487: u = 35 + 1487*256 = 380707, B = 219287314, arrivals 177/177. -/
theorem cell7_arrivals :
    iter 177 219287314 = 1 ∧ iter 177 1973585825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219287314 ↔ P 1973585825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 49395359. -/
theorem cell7_meet : iter 18 219287314 = iter 18 1973585825 := by
  decide +kernel
/-- Cell 8 at j = 1487: u = 419 + 1487*512 = 761763, B = 438775570, arrivals 151/151. -/
theorem cell8_arrivals :
    iter 151 438775570 = 1 ∧ iter 151 3948980129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438775570 ↔ P 3948980129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 17590682. -/
theorem cell8_meet : iter 30 438775570 = iter 30 3948980129 := by
  decide +kernel
/-- Cell 9 at j = 1487: u = 675 + 1487*1024 = 1523363, B = 877457170, arrivals 171/133. -/
theorem cell9_arrivals :
    iter 171 877457170 = 1 ∧ iter 133 7897114529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877457170 ↔ P 7897114529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 170, value 2. -/
theorem cell9_meet : iter 170 877457170 = iter 170 7897114529 := by
  decide +kernel
/-- Cell 10 at j = 1487: u = 163 + 1487*2048 = 3045539, B = 1754230546, arrivals 115/115. -/
theorem cell10_arrivals :
    iter 115 1754230546 = 1 ∧ iter 115 15788074913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1754230546 ↔ P 15788074913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 89, value 2792. -/
theorem cell10_meet : iter 89 1754230546 = iter 89 15788074913 := by
  decide +kernel
/-- Cell 11 at j = 1487: u = 1187 + 1487*4096 = 6091939, B = 3508956946, arrivals 154/116. -/
theorem cell11_arrivals :
    iter 154 3508956946 = 1 ∧ iter 116 31580612513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3508956946 ↔ P 31580612513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 153, value 2. -/
theorem cell11_meet : iter 153 3508956946 = iter 153 31580612513 := by
  decide +kernel
/-- Cell 12 at j = 1487: u = 7331 + 1487*8192 = 12188835, B = 7020769042, arrivals 166/182. -/
theorem cell12_arrivals :
    iter 166 7020769042 = 1 ∧ iter 182 63186921377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7020769042 ↔ P 63186921377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 7020769042 = iter 181 63186921377 := by
  decide +kernel
/-- Cell 13 at j = 1487: u = 3235 + 1487*16384 = 24366243, B = 14034956050, arrivals 121/164. -/
theorem cell13_arrivals :
    iter 121 14034956050 = 1 ∧ iter 164 126314604449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14034956050 ↔ P 126314604449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14034956050 ≠ iter k 126314604449 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1487: u = 11427 + 1487*32768 = 48737443, B = 28072767250, arrivals 138/157. -/
theorem cell14_arrivals :
    iter 138 28072767250 = 1 ∧ iter 157 252654905249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28072767250 ↔ P 252654905249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28072767250 ≠ iter k 252654905249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1487: u = 27811 + 1487*131072 = 194931875, B = 112280760082, arrivals 121/121. -/
theorem cell16_arrivals :
    iter 121 112280760082 = 1 ∧ iter 121 1010526840737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112280760082 ↔ P 1010526840737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 14836088. -/
theorem cell16_meet : iter 43 112280760082 = iter 43 1010526840737 := by
  decide +kernel
/-- Cell 17 at j = 1487: u = 224419 + 1487*262144 = 390032547, B = 224658747154, arrivals 187/187. -/
theorem cell17_arrivals :
    iter 187 224658747154 = 1 ∧ iter 187 2021928724385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224658747154 ↔ P 2021928724385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 119, value 14330. -/
theorem cell17_meet : iter 119 224658747154 = iter 119 2021928724385 := by
  decide +kernel
/-- Cell 18 at j = 1487: u = 93347 + 1487*524288 = 779709603, B = 449112731410, arrivals 199/199. -/
theorem cell18_arrivals :
    iter 199 449112731410 = 1 ∧ iter 199 4042014582689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449112731410 ↔ P 4042014582689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 124, value 299. -/
theorem cell18_meet : iter 124 449112731410 = iter 124 4042014582689 := by
  decide +kernel
/-- Cell 28 at j = 1487: u = 409824419 + 1487*452984832 = 673998269603, B = 388223003291410, arrivals 193/185. -/
theorem cell28_arrivals :
    iter 193 388223003291410 = 1 ∧ iter 185 3494007029622689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388223003291410 ↔ P 3494007029622689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 192, value 2. -/
theorem cell28_meet : iter 192 388223003291410 = iter 192 3494007029622689 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1487: [0, 1, 3, 4, 5, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1713106 ≠ iter k 15417953 ∧
    iter k 3426706 ≠ iter k 30840353 ∧
    iter k 13710610 ≠ iter k 123395489 ∧
    iter k 27419410 ≠ iter k 246774689 ∧
    iter k 54818578 ≠ iter k 493367201 ∧
    iter k 14034956050 ≠ iter k 126314604449 ∧
    iter k 28072767250 ≠ iter k 252654905249 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1487

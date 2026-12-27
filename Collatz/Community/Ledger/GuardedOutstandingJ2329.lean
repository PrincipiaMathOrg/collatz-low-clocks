set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2329.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2329, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2329 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2329.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2329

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










/-- Cell 0 at j = 2329: u = 0 + 2329*2 = 4658, B = 2683090, arrivals 169/150. -/
theorem cell0_arrivals :
    iter 169 2683090 = 1 ∧ iter 150 24147809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2683090 ↔ P 24147809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2683090 ≠ iter k 24147809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2329: u = 1 + 2329*4 = 9317, B = 5366674, arrivals 170/67. -/
theorem cell1_arrivals :
    iter 170 5366674 = 1 ∧ iter 67 48300065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5366674 ↔ P 48300065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5366674 ≠ iter k 48300065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2329: u = 7 + 2329*8 = 18639, B = 10736146, arrivals 125/114. -/
theorem cell2_arrivals :
    iter 125 10736146 = 1 ∧ iter 114 96625313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10736146 ↔ P 96625313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10736146 ≠ iter k 96625313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2329: u = 11 + 2329*16 = 37275, B = 21470482, arrivals 99/237. -/
theorem cell3_arrivals :
    iter 99 21470482 = 1 ∧ iter 237 193234337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21470482 ↔ P 193234337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 236, value 2. -/
theorem cell3_meet : iter 236 21470482 = iter 236 193234337 := by
  decide +kernel
/-- Cell 4 at j = 2329: u = 19 + 2329*32 = 74547, B = 42939154, arrivals 70/100. -/
theorem cell4_arrivals :
    iter 70 42939154 = 1 ∧ iter 100 386452385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42939154 ↔ P 386452385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 2. -/
theorem cell4_meet : iter 99 42939154 = iter 99 386452385 := by
  decide +kernel
/-- Cell 5 at j = 2329: u = 3 + 2329*64 = 149059, B = 85858066, arrivals 174/101. -/
theorem cell5_arrivals :
    iter 174 85858066 = 1 ∧ iter 101 772722593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85858066 ↔ P 772722593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85858066 ≠ iter k 772722593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2329: u = 99 + 2329*128 = 298211, B = 171769618, arrivals 175/213. -/
theorem cell6_arrivals :
    iter 175 171769618 = 1 ∧ iter 213 1545926561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171769618 ↔ P 1545926561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 212, value 2. -/
theorem cell6_meet : iter 212 171769618 = iter 212 1545926561 := by
  decide +kernel
/-- Cell 7 at j = 2329: u = 35 + 2329*256 = 596259, B = 343445266, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 343445266 = 1 ∧ iter 176 3091007393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343445266 ↔ P 3091007393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 51574961. -/
theorem cell7_meet : iter 17 343445266 = iter 17 3091007393 := by
  decide +kernel
/-- Cell 8 at j = 2329: u = 419 + 2329*512 = 1192867, B = 687091474, arrivals 177/150. -/
theorem cell8_arrivals :
    iter 177 687091474 = 1 ∧ iter 150 6183823265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687091474 ↔ P 6183823265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 687091474 ≠ iter k 6183823265 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2329: u = 675 + 2329*1024 = 2385571, B = 1374088978, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 1374088978 = 1 ∧ iter 124 12366800801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1374088978 ↔ P 12366800801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 4080575. -/
theorem cell9_meet : iter 29 1374088978 = iter 29 12366800801 := by
  decide +kernel
/-- Cell 10 at j = 2329: u = 163 + 2329*2048 = 4769955, B = 2747494162, arrivals 133/171. -/
theorem cell10_arrivals :
    iter 133 2747494162 = 1 ∧ iter 171 24727447457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2747494162 ↔ P 24727447457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2747494162 = iter 170 24727447457 := by
  decide +kernel
/-- Cell 11 at j = 2329: u = 1187 + 2329*4096 = 9540771, B = 5495484178, arrivals 134/180. -/
theorem cell11_arrivals :
    iter 134 5495484178 = 1 ∧ iter 180 49459357601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5495484178 ↔ P 49459357601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 179, value 2. -/
theorem cell11_meet : iter 179 5495484178 = iter 179 49459357601 := by
  decide +kernel
/-- Cell 12 at j = 2329: u = 7331 + 2329*8192 = 19086499, B = 10993823506, arrivals 124/227. -/
theorem cell12_arrivals :
    iter 124 10993823506 = 1 ∧ iter 227 98944411553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10993823506 ↔ P 98944411553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10993823506 ≠ iter k 98944411553 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2329: u = 3235 + 2329*16384 = 38161571, B = 21981064978, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 21981064978 = 1 ∧ iter 163 197829584801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21981064978 ↔ P 197829584801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 79, value 49124. -/
theorem cell13_meet : iter 79 21981064978 = iter 79 197829584801 := by
  decide +kernel
/-- Cell 14 at j = 2329: u = 11427 + 2329*32768 = 76328099, B = 43964985106, arrivals 164/183. -/
theorem cell14_arrivals :
    iter 164 43964985106 = 1 ∧ iter 183 395684865953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43964985106 ↔ P 395684865953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43964985106 ≠ iter k 395684865953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2329: u = 27811 + 2329*131072 = 305294499, B = 175849631506, arrivals 166/112. -/
theorem cell16_arrivals :
    iter 166 175849631506 = 1 ∧ iter 112 1582646683553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175849631506 ↔ P 1582646683553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 165, value 2. -/
theorem cell16_meet : iter 165 175849631506 = iter 165 1582646683553 := by
  decide +kernel
/-- Cell 17 at j = 2329: u = 224419 + 2329*262144 = 610757795, B = 351796490002, arrivals 167/224. -/
theorem cell17_arrivals :
    iter 167 351796490002 = 1 ∧ iter 224 3166168410017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351796490002 ↔ P 3166168410017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 351796490002 ≠ iter k 3166168410017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2329: u = 93347 + 2329*524288 = 1221160099, B = 703388217106, arrivals 168/206. -/
theorem cell18_arrivals :
    iter 168 703388217106 = 1 ∧ iter 206 6330493953953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703388217106 ↔ P 6330493953953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 205, value 2. -/
theorem cell18_meet : iter 205 703388217106 = iter 205 6330493953953 := by
  decide +kernel
/-- Cell 28 at j = 2329: u = 409824419 + 2329*452984832 = 1055411498147, B = 607917022932754, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 607917022932754 = 1 ∧ iter 238 5471253206394785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607917022932754 ↔ P 5471253206394785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 126935553647. -/
theorem cell28_meet : iter 36 607917022932754 = iter 36 5471253206394785 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2329: [0, 1, 2, 5, 8, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2683090 ≠ iter k 24147809 ∧
    iter k 5366674 ≠ iter k 48300065 ∧
    iter k 10736146 ≠ iter k 96625313 ∧
    iter k 85858066 ≠ iter k 772722593 ∧
    iter k 687091474 ≠ iter k 6183823265 ∧
    iter k 10993823506 ≠ iter k 98944411553 ∧
    iter k 43964985106 ≠ iter k 395684865953 ∧
    iter k 351796490002 ≠ iter k 3166168410017 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2329

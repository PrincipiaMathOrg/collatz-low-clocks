set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1433.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1433, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1433 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1433.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1433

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










/-- Cell 0 at j = 1433: u = 0 + 1433*2 = 2866, B = 1650898, arrivals 97/127. -/
theorem cell0_arrivals :
    iter 97 1650898 = 1 ∧ iter 127 14858081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1650898 ↔ P 14858081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 1650898 = iter 126 14858081 := by
  decide +kernel
/-- Cell 1 at j = 1433: u = 1 + 1433*4 = 5733, B = 3302290, arrivals 98/109. -/
theorem cell1_arrivals :
    iter 98 3302290 = 1 ∧ iter 109 29720609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3302290 ↔ P 29720609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3302290 ≠ iter k 29720609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1433: u = 7 + 1433*8 = 11471, B = 6607378, arrivals 137/221. -/
theorem cell2_arrivals :
    iter 137 6607378 = 1 ∧ iter 221 59466401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6607378 ↔ P 59466401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 220, value 2. -/
theorem cell2_meet : iter 220 6607378 = iter 220 59466401 := by
  decide +kernel
/-- Cell 3 at j = 1433: u = 11 + 1433*16 = 22939, B = 13212946, arrivals 100/149. -/
theorem cell3_arrivals :
    iter 100 13212946 = 1 ∧ iter 149 118916513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13212946 ↔ P 118916513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13212946 ≠ iter k 118916513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1433: u = 19 + 1433*32 = 45875, B = 26424082, arrivals 158/204. -/
theorem cell4_arrivals :
    iter 158 26424082 = 1 ∧ iter 204 237816737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26424082 ↔ P 237816737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 203, value 2. -/
theorem cell4_meet : iter 203 26424082 = iter 203 237816737 := by
  decide +kernel
/-- Cell 5 at j = 1433: u = 3 + 1433*64 = 91715, B = 52827922, arrivals 132/121. -/
theorem cell5_arrivals :
    iter 132 52827922 = 1 ∧ iter 121 475451297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52827922 ↔ P 475451297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 52827922 ≠ iter k 475451297 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1433: u = 99 + 1433*128 = 183523, B = 105709330, arrivals 160/114. -/
theorem cell6_arrivals :
    iter 160 105709330 = 1 ∧ iter 114 951383969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105709330 ↔ P 951383969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 105709330 = iter 159 951383969 := by
  decide +kernel
/-- Cell 7 at j = 1433: u = 35 + 1433*256 = 366883, B = 211324690, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 211324690 = 1 ∧ iter 161 1901922209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211324690 ↔ P 1901922209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 31734497. -/
theorem cell7_meet : iter 17 211324690 = iter 17 1901922209 := by
  decide +kernel
/-- Cell 8 at j = 1433: u = 419 + 1433*512 = 734115, B = 422850322, arrivals 105/116. -/
theorem cell8_arrivals :
    iter 105 422850322 = 1 ∧ iter 116 3805652897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422850322 ↔ P 3805652897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 422850322 ≠ iter k 3805652897 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1433: u = 675 + 1433*1024 = 1468067, B = 845606674, arrivals 106/106. -/
theorem cell9_arrivals :
    iter 106 845606674 = 1 ∧ iter 106 7610460065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845606674 ↔ P 7610460065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 297956. -/
theorem cell9_meet : iter 40 845606674 = iter 40 7610460065 := by
  decide +kernel
/-- Cell 10 at j = 1433: u = 163 + 1433*2048 = 2934947, B = 1690529554, arrivals 107/210. -/
theorem cell10_arrivals :
    iter 107 1690529554 = 1 ∧ iter 210 15214765985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1690529554 ↔ P 15214765985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1690529554 ≠ iter k 15214765985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1433: u = 1187 + 1433*4096 = 5870755, B = 3381554962, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 3381554962 = 1 ∧ iter 127 30433994657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3381554962 ↔ P 30433994657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 80336495. -/
theorem cell11_meet : iter 26 3381554962 = iter 26 30433994657 := by
  decide +kernel
/-- Cell 12 at j = 1433: u = 7331 + 1433*8192 = 11746467, B = 6765965074, arrivals 109/334. -/
theorem cell12_arrivals :
    iter 109 6765965074 = 1 ∧ iter 334 60893685665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6765965074 ↔ P 60893685665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6765965074 ≠ iter k 60893685665 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1433: u = 3235 + 1433*16384 = 23481507, B = 13525348114, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 13525348114 = 1 ∧ iter 167 121728133025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13525348114 ↔ P 121728133025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 71, value 31844. -/
theorem cell13_meet : iter 71 13525348114 = iter 71 121728133025 := by
  decide +kernel
/-- Cell 14 at j = 1433: u = 11427 + 1433*32768 = 46967971, B = 27053551378, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 27053551378 = 1 ∧ iter 187 243481962401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27053551378 ↔ P 243481962401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 68, value 4585943. -/
theorem cell14_meet : iter 68 27053551378 = iter 68 243481962401 := by
  decide +kernel
/-- Cell 16 at j = 1433: u = 27811 + 1433*131072 = 187853987, B = 108203896594, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 108203896594 = 1 ∧ iter 124 973835069345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108203896594 ↔ P 973835069345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 60249107. -/
theorem cell16_meet : iter 33 108203896594 = iter 33 973835069345 := by
  decide +kernel
/-- Cell 17 at j = 1433: u = 224419 + 1433*262144 = 375876771, B = 216505020178, arrivals 160/160. -/
theorem cell17_arrivals :
    iter 160 216505020178 = 1 ∧ iter 160 1948545181601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216505020178 ↔ P 1948545181601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 3624743. -/
theorem cell17_meet : iter 65 216505020178 = iter 65 1948545181601 := by
  decide +kernel
/-- Cell 18 at j = 1433: u = 93347 + 1433*524288 = 751398051, B = 432805277458, arrivals 199/145. -/
theorem cell18_arrivals :
    iter 199 432805277458 = 1 ∧ iter 145 3895247497121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432805277458 ↔ P 3895247497121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 432805277458 = iter 198 3895247497121 := by
  decide +kernel
/-- Cell 28 at j = 1433: u = 409824419 + 1433*452984832 = 649537088675, B = 374133363076882, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 374133363076882 = 1 ∧ iter 204 3367200267691937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374133363076882 ↔ P 3367200267691937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 78120572033. -/
theorem cell28_meet : iter 36 374133363076882 = iter 36 3367200267691937 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1433: [1, 3, 5, 8, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3302290 ≠ iter k 29720609 ∧
    iter k 13212946 ≠ iter k 118916513 ∧
    iter k 52827922 ≠ iter k 475451297 ∧
    iter k 422850322 ≠ iter k 3805652897 ∧
    iter k 1690529554 ≠ iter k 15214765985 ∧
    iter k 6765965074 ≠ iter k 60893685665 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1433

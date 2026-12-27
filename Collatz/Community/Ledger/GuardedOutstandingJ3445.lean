set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3445.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3445, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3445 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3445.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3445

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










/-- Cell 0 at j = 3445: u = 0 + 3445*2 = 6890, B = 3968722, arrivals 95/114. -/
theorem cell0_arrivals :
    iter 95 3968722 = 1 ∧ iter 114 35718497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3968722 ↔ P 35718497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3968722 ≠ iter k 35718497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3445: u = 1 + 3445*4 = 13781, B = 7937938, arrivals 96/131. -/
theorem cell1_arrivals :
    iter 96 7937938 = 1 ∧ iter 131 71441441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7937938 ↔ P 71441441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7937938 ≠ iter k 71441441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3445: u = 7 + 3445*8 = 27567, B = 15878674, arrivals 113/135. -/
theorem cell2_arrivals :
    iter 113 15878674 = 1 ∧ iter 135 142908065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15878674 ↔ P 142908065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 15878674 = iter 134 142908065 := by
  decide +kernel
/-- Cell 3 at j = 3445: u = 11 + 3445*16 = 55131, B = 31755538, arrivals 171/114. -/
theorem cell3_arrivals :
    iter 171 31755538 = 1 ∧ iter 114 285799841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31755538 ↔ P 285799841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31755538 ≠ iter k 285799841 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3445: u = 19 + 3445*32 = 110259, B = 63509266, arrivals 88/199. -/
theorem cell4_arrivals :
    iter 88 63509266 = 1 ∧ iter 199 571583393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63509266 ↔ P 571583393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63509266 ≠ iter k 571583393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3445: u = 3 + 3445*64 = 220483, B = 126998290, arrivals 73/116. -/
theorem cell5_arrivals :
    iter 73 126998290 = 1 ∧ iter 116 1142984609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126998290 ↔ P 1142984609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 126998290 ≠ iter k 1142984609 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3445: u = 99 + 3445*128 = 441059, B = 254050066, arrivals 139/117. -/
theorem cell6_arrivals :
    iter 139 254050066 = 1 ∧ iter 117 2286450593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254050066 ↔ P 2286450593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 254050066 = iter 138 2286450593 := by
  decide +kernel
/-- Cell 7 at j = 3445: u = 35 + 3445*256 = 881955, B = 508006162, arrivals 213/121. -/
theorem cell7_arrivals :
    iter 213 508006162 = 1 ∧ iter 121 4572055457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508006162 ↔ P 4572055457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 212, value 2. -/
theorem cell7_meet : iter 212 508006162 = iter 212 4572055457 := by
  decide +kernel
/-- Cell 8 at j = 3445: u = 419 + 3445*512 = 1764259, B = 1016213266, arrivals 141/92. -/
theorem cell8_arrivals :
    iter 141 1016213266 = 1 ∧ iter 92 9145919393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016213266 ↔ P 9145919393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1016213266 ≠ iter k 9145919393 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3445: u = 675 + 3445*1024 = 3528355, B = 2032332562, arrivals 120/177. -/
theorem cell9_arrivals :
    iter 120 2032332562 = 1 ∧ iter 177 18290993057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2032332562 ↔ P 18290993057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2032332562 ≠ iter k 18290993057 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3445: u = 163 + 3445*2048 = 7055523, B = 4063981330, arrivals 143/197. -/
theorem cell10_arrivals :
    iter 143 4063981330 = 1 ∧ iter 197 36575831969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4063981330 ↔ P 36575831969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 4063981330 = iter 196 36575831969 := by
  decide +kernel
/-- Cell 11 at j = 3445: u = 1187 + 3445*4096 = 14111907, B = 8128458514, arrivals 244/152. -/
theorem cell11_arrivals :
    iter 244 8128458514 = 1 ∧ iter 152 73156126625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8128458514 ↔ P 73156126625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 243, value 2. -/
theorem cell11_meet : iter 243 8128458514 = iter 243 73156126625 := by
  decide +kernel
/-- Cell 12 at j = 3445: u = 7331 + 3445*8192 = 28228771, B = 16259772178, arrivals 180/321. -/
theorem cell12_arrivals :
    iter 180 16259772178 = 1 ∧ iter 321 146337949601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16259772178 ↔ P 146337949601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16259772178 ≠ iter k 146337949601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3445: u = 3235 + 3445*16384 = 56446115, B = 32512962322, arrivals 127/238. -/
theorem cell13_arrivals :
    iter 127 32512962322 = 1 ∧ iter 238 292616660897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32512962322 ↔ P 292616660897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32512962322 ≠ iter k 292616660897 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3445: u = 11427 + 3445*32768 = 112897187, B = 65028779794, arrivals 147/147. -/
theorem cell14_arrivals :
    iter 147 65028779794 = 1 ∧ iter 147 585259018145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65028779794 ↔ P 585259018145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 549920117. -/
theorem cell14_meet : iter 37 65028779794 = iter 37 585259018145 := by
  decide +kernel
/-- Cell 16 at j = 3445: u = 27811 + 3445*131072 = 451570851, B = 260104810258, arrivals 130/130. -/
theorem cell16_arrivals :
    iter 130 260104810258 = 1 ∧ iter 130 2340943292321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260104810258 ↔ P 2340943292321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 94, value 4313. -/
theorem cell16_meet : iter 94 260104810258 = iter 94 2340943292321 := by
  decide +kernel
/-- Cell 17 at j = 3445: u = 224419 + 3445*262144 = 903310499, B = 520306847506, arrivals 204/204. -/
theorem cell17_arrivals :
    iter 204 520306847506 = 1 ∧ iter 204 4682761627553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520306847506 ↔ P 4682761627553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 65, value 2903672. -/
theorem cell17_meet : iter 65 520306847506 = iter 65 4682761627553 := by
  decide +kernel
/-- Cell 18 at j = 3445: u = 93347 + 3445*524288 = 1806265507, B = 1040408932114, arrivals 148/243. -/
theorem cell18_arrivals :
    iter 148 1040408932114 = 1 ∧ iter 243 9363680389025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040408932114 ↔ P 9363680389025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1040408932114 ≠ iter k 9363680389025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3445: u = 409824419 + 3445*452984832 = 1560942570659, B = 899102920699666, arrivals 137/267. -/
theorem cell28_arrivals :
    iter 137 899102920699666 = 1 ∧ iter 267 8091926286296993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899102920699666 ↔ P 8091926286296993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 2. -/
theorem cell28_meet : iter 266 899102920699666 = iter 266 8091926286296993 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3445: [0, 1, 3, 4, 5, 8, 9, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3968722 ≠ iter k 35718497 ∧
    iter k 7937938 ≠ iter k 71441441 ∧
    iter k 31755538 ≠ iter k 285799841 ∧
    iter k 63509266 ≠ iter k 571583393 ∧
    iter k 126998290 ≠ iter k 1142984609 ∧
    iter k 1016213266 ≠ iter k 9145919393 ∧
    iter k 2032332562 ≠ iter k 18290993057 ∧
    iter k 16259772178 ≠ iter k 146337949601 ∧
    iter k 32512962322 ≠ iter k 292616660897 ∧
    iter k 1040408932114 ≠ iter k 9363680389025 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3445

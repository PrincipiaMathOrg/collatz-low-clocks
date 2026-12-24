set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 975.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 975, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 975 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 975.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ975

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










/-- Cell 0 at j = 975: u = 0 + 975*2 = 1950, B = 1123282, arrivals 106/60. -/
theorem cell0_arrivals :
    iter 106 1123282 = 1 ∧ iter 60 10109537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1123282 ↔ P 10109537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 1123282 = iter 105 10109537 := by
  decide +kernel
/-- Cell 1 at j = 975: u = 1 + 975*4 = 3901, B = 2247058, arrivals 75/175. -/
theorem cell1_arrivals :
    iter 75 2247058 = 1 ∧ iter 175 20223521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2247058 ↔ P 20223521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 174, value 2. -/
theorem cell1_meet : iter 174 2247058 = iter 174 20223521 := by
  decide +kernel
/-- Cell 2 at j = 975: u = 7 + 975*8 = 7807, B = 4496914, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 4496914 = 1 ∧ iter 92 40472225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4496914 ↔ P 40472225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 47, value 27074. -/
theorem cell2_meet : iter 47 4496914 = iter 47 40472225 := by
  decide +kernel
/-- Cell 3 at j = 975: u = 11 + 975*16 = 15611, B = 8992018, arrivals 139/139. -/
theorem cell3_arrivals :
    iter 139 8992018 = 1 ∧ iter 139 80928161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8992018 ↔ P 80928161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 69, value 2288. -/
theorem cell3_meet : iter 69 8992018 = iter 69 80928161 := by
  decide +kernel
/-- Cell 4 at j = 975: u = 19 + 975*32 = 31219, B = 17982226, arrivals 140/113. -/
theorem cell4_arrivals :
    iter 140 17982226 = 1 ∧ iter 113 161840033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17982226 ↔ P 161840033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17982226 ≠ iter k 161840033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 975: u = 3 + 975*64 = 62403, B = 35944210, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 35944210 = 1 ∧ iter 130 323497889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35944210 ↔ P 323497889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 21665. -/
theorem cell5_meet : iter 63 35944210 = iter 63 323497889 := by
  decide +kernel
/-- Cell 6 at j = 975: u = 99 + 975*128 = 124899, B = 71941906, arrivals 115/80. -/
theorem cell6_arrivals :
    iter 115 71941906 = 1 ∧ iter 80 647477153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71941906 ↔ P 647477153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 71941906 ≠ iter k 647477153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 975: u = 35 + 975*256 = 249635, B = 143789842, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 143789842 = 1 ∧ iter 81 1294108577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143789842 ↔ P 1294108577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 32389247. -/
theorem cell7_meet : iter 18 143789842 = iter 18 1294108577 := by
  decide +kernel
/-- Cell 8 at j = 975: u = 419 + 975*512 = 499619, B = 287780626, arrivals 114/82. -/
theorem cell8_arrivals :
    iter 114 287780626 = 1 ∧ iter 82 2590025633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287780626 ↔ P 2590025633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 113, value 2. -/
theorem cell8_meet : iter 113 287780626 = iter 113 2590025633 := by
  decide +kernel
/-- Cell 9 at j = 975: u = 675 + 975*1024 = 999075, B = 575467282, arrivals 183/183. -/
theorem cell9_arrivals :
    iter 183 575467282 = 1 ∧ iter 183 5179205537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575467282 ↔ P 5179205537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 12977273. -/
theorem cell9_meet : iter 34 575467282 = iter 34 5179205537 := by
  decide +kernel
/-- Cell 10 at j = 975: u = 163 + 975*2048 = 1996963, B = 1150250770, arrivals 116/165. -/
theorem cell10_arrivals :
    iter 116 1150250770 = 1 ∧ iter 165 10352256929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150250770 ↔ P 10352256929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1150250770 ≠ iter k 10352256929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 975: u = 1187 + 975*4096 = 3994787, B = 2300997394, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 2300997394 = 1 ∧ iter 169 20708976545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2300997394 ↔ P 20708976545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 6156803. -/
theorem cell11_meet : iter 45 2300997394 = iter 45 20708976545 := by
  decide +kernel
/-- Cell 12 at j = 975: u = 7331 + 975*8192 = 7994531, B = 4604849938, arrivals 156/121. -/
theorem cell12_arrivals :
    iter 156 4604849938 = 1 ∧ iter 121 41443649441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4604849938 ↔ P 41443649441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4604849938 ≠ iter k 41443649441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 975: u = 3235 + 975*16384 = 15977635, B = 9203117842, arrivals 168/122. -/
theorem cell13_arrivals :
    iter 168 9203117842 = 1 ∧ iter 122 82828060577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9203117842 ↔ P 82828060577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 9203117842 = iter 167 82828060577 := by
  decide +kernel
/-- Cell 14 at j = 975: u = 11427 + 975*32768 = 31960227, B = 18409090834, arrivals 261/261. -/
theorem cell14_arrivals :
    iter 261 18409090834 = 1 ∧ iter 261 165681817505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18409090834 ↔ P 165681817505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 9489494. -/
theorem cell14_meet : iter 87 18409090834 = iter 87 165681817505 := by
  decide +kernel
/-- Cell 16 at j = 975: u = 27811 + 975*131072 = 127823011, B = 73626054418, arrivals 90/125. -/
theorem cell16_arrivals :
    iter 90 73626054418 = 1 ∧ iter 125 662634489761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73626054418 ↔ P 662634489761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 73626054418 ≠ iter k 662634489761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 975: u = 224419 + 975*262144 = 255814819, B = 147349335826, arrivals 134/229. -/
theorem cell17_arrivals :
    iter 134 147349335826 = 1 ∧ iter 229 1326144022433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147349335826 ↔ P 1326144022433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 147349335826 ≠ iter k 1326144022433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 975: u = 93347 + 975*524288 = 511274147, B = 294493908754, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 294493908754 = 1 ∧ iter 173 2650445178785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294493908754 ↔ P 2650445178785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 64, value 9860879. -/
theorem cell18_meet : iter 64 294493908754 = iter 64 2650445178785 := by
  decide +kernel
/-- Cell 28 at j = 975: u = 409824419 + 975*452984832 = 442070035619, B = 254632340516626, arrivals 170/289. -/
theorem cell28_arrivals :
    iter 170 254632340516626 = 1 ∧ iter 289 2291691064649633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254632340516626 ↔ P 2291691064649633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 254632340516626 ≠ iter k 2291691064649633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 975: [4, 6, 10, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17982226 ≠ iter k 161840033 ∧
    iter k 71941906 ≠ iter k 647477153 ∧
    iter k 1150250770 ≠ iter k 10352256929 ∧
    iter k 4604849938 ≠ iter k 41443649441 ∧
    iter k 73626054418 ≠ iter k 662634489761 ∧
    iter k 147349335826 ≠ iter k 1326144022433 ∧
    iter k 254632340516626 ≠ iter k 2291691064649633 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ975

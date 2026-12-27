set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1314.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1314, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1314 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1314.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1314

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










/-- Cell 0 at j = 1314: u = 0 + 1314*2 = 2628, B = 1513810, arrivals 81/211. -/
theorem cell0_arrivals :
    iter 81 1513810 = 1 ∧ iter 211 13624289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1513810 ↔ P 13624289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 210, value 2. -/
theorem cell0_meet : iter 210 1513810 = iter 210 13624289 := by
  decide +kernel
/-- Cell 1 at j = 1314: u = 1 + 1314*4 = 5257, B = 3028114, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 3028114 = 1 ∧ iter 82 27253025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3028114 ↔ P 27253025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 63947. -/
theorem cell1_meet : iter 23 3028114 = iter 23 27253025 := by
  decide +kernel
/-- Cell 2 at j = 1314: u = 7 + 1314*8 = 10519, B = 6059026, arrivals 102/148. -/
theorem cell2_arrivals :
    iter 102 6059026 = 1 ∧ iter 148 54531233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6059026 ↔ P 54531233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 6059026 = iter 147 54531233 := by
  decide +kernel
/-- Cell 3 at j = 1314: u = 11 + 1314*16 = 21035, B = 12116242, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 12116242 = 1 ∧ iter 149 109046177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12116242 ↔ P 109046177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 3070388. -/
theorem cell3_meet : iter 21 12116242 = iter 21 109046177 := by
  decide +kernel
/-- Cell 4 at j = 1314: u = 19 + 1314*32 = 42067, B = 24230674, arrivals 169/93. -/
theorem cell4_arrivals :
    iter 169 24230674 = 1 ∧ iter 93 218076065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24230674 ↔ P 218076065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 24230674 = iter 168 218076065 := by
  decide +kernel
/-- Cell 5 at j = 1314: u = 3 + 1314*64 = 84099, B = 48441106, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 48441106 = 1 ∧ iter 151 435969953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48441106 ↔ P 435969953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 4091834. -/
theorem cell5_meet : iter 21 48441106 = iter 21 435969953 := by
  decide +kernel
/-- Cell 6 at j = 1314: u = 99 + 1314*128 = 168291, B = 96935698, arrivals 133/152. -/
theorem cell6_arrivals :
    iter 133 96935698 = 1 ∧ iter 152 872421281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96935698 ↔ P 872421281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 96935698 ≠ iter k 872421281 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1314: u = 35 + 1314*256 = 336419, B = 193777426, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 193777426 = 1 ∧ iter 148 1743996833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193777426 ↔ P 1743996833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 58, value 138422. -/
theorem cell7_meet : iter 58 193777426 = iter 58 1743996833 := by
  decide +kernel
/-- Cell 8 at j = 1314: u = 419 + 1314*512 = 673187, B = 387755794, arrivals 173/211. -/
theorem cell8_arrivals :
    iter 173 387755794 = 1 ∧ iter 211 3489802145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387755794 ↔ P 3489802145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 210, value 2. -/
theorem cell8_meet : iter 210 387755794 = iter 210 3489802145 := by
  decide +kernel
/-- Cell 9 at j = 1314: u = 675 + 1314*1024 = 1346211, B = 775417618, arrivals 101/166. -/
theorem cell9_arrivals :
    iter 101 775417618 = 1 ∧ iter 166 6978758561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775417618 ↔ P 6978758561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 775417618 ≠ iter k 6978758561 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1314: u = 163 + 1314*2048 = 2691235, B = 1550151442, arrivals 91/221. -/
theorem cell10_arrivals :
    iter 91 1550151442 = 1 ∧ iter 221 13951362977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1550151442 ↔ P 13951362977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 220, value 2. -/
theorem cell10_meet : iter 220 1550151442 = iter 220 13951362977 := by
  decide +kernel
/-- Cell 11 at j = 1314: u = 1187 + 1314*4096 = 5383331, B = 3100798738, arrivals 157/176. -/
theorem cell11_arrivals :
    iter 157 3100798738 = 1 ∧ iter 176 27907188641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3100798738 ↔ P 27907188641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3100798738 ≠ iter k 27907188641 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1314: u = 7331 + 1314*8192 = 10771619, B = 6204452626, arrivals 185/139. -/
theorem cell12_arrivals :
    iter 185 6204452626 = 1 ∧ iter 139 55840073633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6204452626 ↔ P 55840073633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 6204452626 = iter 184 55840073633 := by
  decide +kernel
/-- Cell 13 at j = 1314: u = 3235 + 1314*16384 = 21531811, B = 12402323218, arrivals 178/170. -/
theorem cell13_arrivals :
    iter 178 12402323218 = 1 ∧ iter 170 111620908961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12402323218 ↔ P 111620908961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 12402323218 = iter 177 111620908961 := by
  decide +kernel
/-- Cell 14 at j = 1314: u = 11427 + 1314*32768 = 43068579, B = 24807501586, arrivals 106/187. -/
theorem cell14_arrivals :
    iter 106 24807501586 = 1 ∧ iter 187 223267514273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24807501586 ↔ P 223267514273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24807501586 ≠ iter k 223267514273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1314: u = 27811 + 1314*131072 = 172256419, B = 99219697426, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 99219697426 = 1 ∧ iter 157 892977276833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99219697426 ↔ P 892977276833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 331479641. -/
theorem cell16_meet : iter 32 99219697426 = iter 32 892977276833 := by
  decide +kernel
/-- Cell 17 at j = 1314: u = 224419 + 1314*262144 = 344681635, B = 198536621842, arrivals 220/220. -/
theorem cell17_arrivals :
    iter 220 198536621842 = 1 ∧ iter 220 1786829596577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198536621842 ↔ P 1786829596577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 95, value 14807. -/
theorem cell17_meet : iter 95 198536621842 = iter 95 1786829596577 := by
  decide +kernel
/-- Cell 18 at j = 1314: u = 93347 + 1314*524288 = 689007779, B = 396868480786, arrivals 145/183. -/
theorem cell18_arrivals :
    iter 145 396868480786 = 1 ∧ iter 183 3571816327073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396868480786 ↔ P 3571816327073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 396868480786 = iter 182 3571816327073 := by
  decide +kernel
/-- Cell 28 at j = 1314: u = 409824419 + 1314*452984832 = 595631893667, B = 343083970752274, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 343083970752274 = 1 ∧ iter 264 3087755736770465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343083970752274 ↔ P 3087755736770465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 61268652602. -/
theorem cell28_meet : iter 60 343083970752274 = iter 60 3087755736770465 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1314: [6, 9, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 96935698 ≠ iter k 872421281 ∧
    iter k 775417618 ≠ iter k 6978758561 ∧
    iter k 3100798738 ≠ iter k 27907188641 ∧
    iter k 24807501586 ≠ iter k 223267514273 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1314

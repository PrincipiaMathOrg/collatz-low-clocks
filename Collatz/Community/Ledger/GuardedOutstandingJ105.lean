set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 105.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 105, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 105 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 105.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ105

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










/-- Cell 0 at j = 105: u = 0 + 105*2 = 210, B = 121042, arrivals 63/174. -/
theorem cell0_arrivals :
    iter 63 121042 = 1 ∧ iter 174 1089377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121042 ↔ P 1089377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 121042 ≠ iter k 1089377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 105: u = 1 + 105*4 = 421, B = 242578, arrivals 137/80. -/
theorem cell1_arrivals :
    iter 137 242578 = 1 ∧ iter 80 2183201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242578 ↔ P 2183201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 242578 ≠ iter k 2183201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 105: u = 7 + 105*8 = 847, B = 487954, arrivals 146/100. -/
theorem cell2_arrivals :
    iter 146 487954 = 1 ∧ iter 100 4391585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487954 ↔ P 4391585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 487954 = iter 145 4391585 := by
  decide +kernel
/-- Cell 3 at j = 105: u = 11 + 105*16 = 1691, B = 974098, arrivals 101/112. -/
theorem cell3_arrivals :
    iter 101 974098 = 1 ∧ iter 112 8766881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974098 ↔ P 8766881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 974098 ≠ iter k 8766881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 105: u = 19 + 105*32 = 3379, B = 1946386, arrivals 75/159. -/
theorem cell4_arrivals :
    iter 75 1946386 = 1 ∧ iter 159 17517473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1946386 ↔ P 17517473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 1946386 = iter 158 17517473 := by
  decide +kernel
/-- Cell 5 at j = 105: u = 3 + 105*64 = 6723, B = 3872530, arrivals 122/160. -/
theorem cell5_arrivals :
    iter 122 3872530 = 1 ∧ iter 160 34852769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3872530 ↔ P 34852769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 3872530 = iter 159 34852769 := by
  decide +kernel
/-- Cell 6 at j = 105: u = 99 + 105*128 = 13539, B = 7798546, arrivals 207/207. -/
theorem cell6_arrivals :
    iter 207 7798546 = 1 ∧ iter 207 70186913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7798546 ↔ P 70186913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 6669803. -/
theorem cell6_meet : iter 24 7798546 = iter 24 70186913 := by
  decide +kernel
/-- Cell 7 at j = 105: u = 35 + 105*256 = 26915, B = 15503122, arrivals 227/227. -/
theorem cell7_arrivals :
    iter 227 15503122 = 1 ∧ iter 227 139528097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15503122 ↔ P 139528097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 2328095. -/
theorem cell7_meet : iter 17 15503122 = iter 17 139528097 := by
  decide +kernel
/-- Cell 8 at j = 105: u = 419 + 105*512 = 54179, B = 31207186, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 31207186 = 1 ∧ iter 106 280864673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31207186 ↔ P 280864673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 1757387. -/
theorem cell8_meet : iter 20 31207186 = iter 20 280864673 := by
  decide +kernel
/-- Cell 9 at j = 105: u = 675 + 105*1024 = 108195, B = 62320402, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 62320402 = 1 ∧ iter 137 560883617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62320402 ↔ P 560883617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 1754741. -/
theorem cell9_meet : iter 21 62320402 = iter 21 560883617 := by
  decide +kernel
/-- Cell 10 at j = 105: u = 163 + 105*2048 = 215203, B = 123957010, arrivals 127/89. -/
theorem cell10_arrivals :
    iter 127 123957010 = 1 ∧ iter 89 1115613089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123957010 ↔ P 1115613089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 126, value 2. -/
theorem cell10_meet : iter 126 123957010 = iter 126 1115613089 := by
  decide +kernel
/-- Cell 11 at j = 105: u = 1187 + 105*4096 = 431267, B = 248409874, arrivals 90/128. -/
theorem cell11_arrivals :
    iter 90 248409874 = 1 ∧ iter 128 2235688865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248409874 ↔ P 2235688865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 2. -/
theorem cell11_meet : iter 127 248409874 = iter 127 2235688865 := by
  decide +kernel
/-- Cell 12 at j = 105: u = 7331 + 105*8192 = 867491, B = 499674898, arrivals 140/194. -/
theorem cell12_arrivals :
    iter 140 499674898 = 1 ∧ iter 194 4497074081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499674898 ↔ P 4497074081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 499674898 = iter 193 4497074081 := by
  decide +kernel
/-- Cell 13 at j = 105: u = 3235 + 105*16384 = 1723555, B = 992767762, arrivals 141/160. -/
theorem cell13_arrivals :
    iter 141 992767762 = 1 ∧ iter 160 8934909857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992767762 ↔ P 8934909857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 992767762 ≠ iter k 8934909857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 105: u = 11427 + 105*32768 = 3452067, B = 1988390674, arrivals 158/126. -/
theorem cell14_arrivals :
    iter 158 1988390674 = 1 ∧ iter 126 17895516065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1988390674 ↔ P 17895516065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 1988390674 = iter 157 17895516065 := by
  decide +kernel
/-- Cell 16 at j = 105: u = 27811 + 105*131072 = 13790371, B = 7943253778, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 7943253778 = 1 ∧ iter 114 71489284001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7943253778 ↔ P 71489284001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 1316. -/
theorem cell16_meet : iter 78 7943253778 = iter 78 71489284001 := by
  decide +kernel
/-- Cell 17 at j = 105: u = 224419 + 105*262144 = 27749539, B = 15983734546, arrivals 218/129. -/
theorem cell17_arrivals :
    iter 218 15983734546 = 1 ∧ iter 129 143853610913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15983734546 ↔ P 143853610913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 15983734546 ≠ iter k 143853610913 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 105: u = 93347 + 105*524288 = 55143587, B = 31762706194, arrivals 89/192. -/
theorem cell18_arrivals :
    iter 89 31762706194 = 1 ∧ iter 192 285864355745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31762706194 ↔ P 285864355745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 31762706194 ≠ iter k 285864355745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 105: u = 409824419 + 105*452984832 = 47973231779, B = 27632581504786, arrivals 167/205. -/
theorem cell28_arrivals :
    iter 167 27632581504786 = 1 ∧ iter 205 248693233543073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27632581504786 ↔ P 248693233543073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 204, value 2. -/
theorem cell28_meet : iter 204 27632581504786 = iter 204 248693233543073 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 105: [0, 1, 3, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 121042 ≠ iter k 1089377 ∧
    iter k 242578 ≠ iter k 2183201 ∧
    iter k 974098 ≠ iter k 8766881 ∧
    iter k 992767762 ≠ iter k 8934909857 ∧
    iter k 15983734546 ≠ iter k 143853610913 ∧
    iter k 31762706194 ≠ iter k 285864355745 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ105

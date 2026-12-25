set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2653.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2653, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2653 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2653.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2653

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










/-- Cell 0 at j = 2653: u = 0 + 2653*2 = 5306, B = 3056338, arrivals 128/128. -/
theorem cell0_arrivals :
    iter 128 3056338 = 1 ∧ iter 128 27507041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3056338 ↔ P 27507041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 38. -/
theorem cell0_meet : iter 113 3056338 = iter 113 27507041 := by
  decide +kernel
/-- Cell 1 at j = 2653: u = 1 + 2653*4 = 10613, B = 6113170, arrivals 91/91. -/
theorem cell1_arrivals :
    iter 91 6113170 = 1 ∧ iter 91 55018529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6113170 ↔ P 55018529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 67, value 692. -/
theorem cell1_meet : iter 67 6113170 = iter 67 55018529 := by
  decide +kernel
/-- Cell 2 at j = 2653: u = 7 + 2653*8 = 21231, B = 12229138, arrivals 130/130. -/
theorem cell2_arrivals :
    iter 130 12229138 = 1 ∧ iter 130 110062241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12229138 ↔ P 110062241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 38. -/
theorem cell2_meet : iter 115 12229138 = iter 115 110062241 := by
  decide +kernel
/-- Cell 3 at j = 2653: u = 11 + 2653*16 = 42459, B = 24456466, arrivals 131/150. -/
theorem cell3_arrivals :
    iter 131 24456466 = 1 ∧ iter 150 220108193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24456466 ↔ P 220108193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24456466 ≠ iter k 220108193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2653: u = 19 + 2653*32 = 84915, B = 48911122, arrivals 151/208. -/
theorem cell4_arrivals :
    iter 151 48911122 = 1 ∧ iter 208 440200097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48911122 ↔ P 440200097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48911122 ≠ iter k 440200097 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2653: u = 3 + 2653*64 = 169795, B = 97802002, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 97802002 = 1 ∧ iter 133 880218017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97802002 ↔ P 880218017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 79, value 17705. -/
theorem cell5_meet : iter 79 97802002 = iter 79 880218017 := by
  decide +kernel
/-- Cell 6 at j = 2653: u = 99 + 2653*128 = 339683, B = 195657490, arrivals 96/137. -/
theorem cell6_arrivals :
    iter 96 195657490 = 1 ∧ iter 137 1760917409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195657490 ↔ P 1760917409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 195657490 ≠ iter k 1760917409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2653: u = 35 + 2653*256 = 679203, B = 391221010, arrivals 135/100. -/
theorem cell7_arrivals :
    iter 135 391221010 = 1 ∧ iter 100 3520989089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391221010 ↔ P 3520989089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 391221010 ≠ iter k 3520989089 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2653: u = 419 + 2653*512 = 1358755, B = 782642962, arrivals 136/258. -/
theorem cell8_arrivals :
    iter 136 782642962 = 1 ∧ iter 258 7043786657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782642962 ↔ P 7043786657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 257, value 2. -/
theorem cell8_meet : iter 257 782642962 = iter 257 7043786657 := by
  decide +kernel
/-- Cell 9 at j = 2653: u = 675 + 2653*1024 = 2717347, B = 1565191954, arrivals 156/278. -/
theorem cell9_arrivals :
    iter 156 1565191954 = 1 ∧ iter 278 14086727585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1565191954 ↔ P 14086727585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 277, value 2. -/
theorem cell9_meet : iter 277 1565191954 = iter 277 14086727585 := by
  decide +kernel
/-- Cell 10 at j = 2653: u = 163 + 2653*2048 = 5433507, B = 3129700114, arrivals 214/100. -/
theorem cell10_arrivals :
    iter 214 3129700114 = 1 ∧ iter 100 28167301025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3129700114 ↔ P 28167301025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 3129700114 = iter 213 28167301025 := by
  decide +kernel
/-- Cell 11 at j = 2653: u = 1187 + 2653*4096 = 10867875, B = 6259896082, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 6259896082 = 1 ∧ iter 139 56339064737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6259896082 ↔ P 56339064737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 124, value 38. -/
theorem cell11_meet : iter 124 6259896082 = iter 124 56339064737 := by
  decide +kernel
/-- Cell 12 at j = 2653: u = 7331 + 2653*8192 = 21740707, B = 12522647314, arrivals 140/197. -/
theorem cell12_arrivals :
    iter 140 12522647314 = 1 ∧ iter 197 112703825825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12522647314 ↔ P 112703825825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12522647314 ≠ iter k 112703825825 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2653: u = 3235 + 2653*16384 = 43469987, B = 25038712594, arrivals 141/152. -/
theorem cell13_arrivals :
    iter 141 25038712594 = 1 ∧ iter 152 225348413345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25038712594 ↔ P 225348413345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25038712594 ≠ iter k 225348413345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2653: u = 11427 + 2653*32768 = 86944931, B = 50080280338, arrivals 207/245. -/
theorem cell14_arrivals :
    iter 207 50080280338 = 1 ∧ iter 245 450722523041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50080280338 ↔ P 450722523041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 244, value 2. -/
theorem cell14_meet : iter 244 50080280338 = iter 244 450722523041 := by
  decide +kernel
/-- Cell 16 at j = 2653: u = 27811 + 2653*131072 = 347761827, B = 200310812434, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 200310812434 = 1 ∧ iter 155 1802797311905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200310812434 ↔ P 1802797311905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 83, value 83936. -/
theorem cell16_meet : iter 83 200310812434 = iter 83 1802797311905 := by
  decide +kernel
/-- Cell 17 at j = 2653: u = 224419 + 2653*262144 = 695692451, B = 400718851858, arrivals 107/210. -/
theorem cell17_arrivals :
    iter 107 400718851858 = 1 ∧ iter 210 3606469666721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400718851858 ↔ P 3606469666721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 400718851858 ≠ iter k 3606469666721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2653: u = 93347 + 2653*524288 = 1391029411, B = 801232940818, arrivals 157/195. -/
theorem cell18_arrivals :
    iter 157 801232940818 = 1 ∧ iter 195 7211096467361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801232940818 ↔ P 7211096467361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 801232940818 = iter 194 7211096467361 := by
  decide +kernel
/-- Cell 28 at j = 2653: u = 409824419 + 2653*452984832 = 1202178583715, B = 692454864219922, arrivals 200/200. -/
theorem cell28_arrivals :
    iter 200 692454864219922 = 1 ∧ iter 200 6232093777979297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692454864219922 ↔ P 6232093777979297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 103, value 49019024. -/
theorem cell28_meet : iter 103 692454864219922 = iter 103 6232093777979297 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2653: [3, 4, 6, 7, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 24456466 ≠ iter k 220108193 ∧
    iter k 48911122 ≠ iter k 440200097 ∧
    iter k 195657490 ≠ iter k 1760917409 ∧
    iter k 391221010 ≠ iter k 3520989089 ∧
    iter k 12522647314 ≠ iter k 112703825825 ∧
    iter k 25038712594 ≠ iter k 225348413345 ∧
    iter k 400718851858 ≠ iter k 3606469666721 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2653

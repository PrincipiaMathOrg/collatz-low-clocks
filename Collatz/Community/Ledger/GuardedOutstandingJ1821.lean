set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1821.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1821, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1821 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1821.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1821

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










/-- Cell 0 at j = 1821: u = 0 + 1821*2 = 3642, B = 2097874, arrivals 72/156. -/
theorem cell0_arrivals :
    iter 72 2097874 = 1 ∧ iter 156 18880865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2097874 ↔ P 18880865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 155, value 2. -/
theorem cell0_meet : iter 155 2097874 = iter 155 18880865 := by
  decide +kernel
/-- Cell 1 at j = 1821: u = 1 + 1821*4 = 7285, B = 4196242, arrivals 73/157. -/
theorem cell1_arrivals :
    iter 73 4196242 = 1 ∧ iter 157 37766177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4196242 ↔ P 37766177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 4196242 = iter 156 37766177 := by
  decide +kernel
/-- Cell 2 at j = 1821: u = 7 + 1821*8 = 14575, B = 8395282, arrivals 234/93. -/
theorem cell2_arrivals :
    iter 234 8395282 = 1 ∧ iter 93 75557537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8395282 ↔ P 75557537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8395282 ≠ iter k 75557537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1821: u = 11 + 1821*16 = 29147, B = 16788754, arrivals 94/124. -/
theorem cell3_arrivals :
    iter 94 16788754 = 1 ∧ iter 124 151098785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16788754 ↔ P 151098785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 2. -/
theorem cell3_meet : iter 123 16788754 = iter 123 151098785 := by
  decide +kernel
/-- Cell 4 at j = 1821: u = 19 + 1821*32 = 58291, B = 33575698, arrivals 95/95. -/
theorem cell4_arrivals :
    iter 95 33575698 = 1 ∧ iter 95 302181281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33575698 ↔ P 302181281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 1617104. -/
theorem cell4_meet : iter 44 33575698 = iter 44 302181281 := by
  decide +kernel
/-- Cell 5 at j = 1821: u = 3 + 1821*64 = 116547, B = 67131154, arrivals 256/153. -/
theorem cell5_arrivals :
    iter 256 67131154 = 1 ∧ iter 153 604180385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67131154 ↔ P 604180385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67131154 ≠ iter k 604180385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1821: u = 99 + 1821*128 = 233187, B = 134315794, arrivals 62/127. -/
theorem cell6_arrivals :
    iter 62 134315794 = 1 ∧ iter 127 1208842145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134315794 ↔ P 1208842145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 134315794 ≠ iter k 1208842145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1821: u = 35 + 1821*256 = 466211, B = 268537618, arrivals 98/201. -/
theorem cell7_arrivals :
    iter 98 268537618 = 1 ∧ iter 201 2416838561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268537618 ↔ P 2416838561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 268537618 ≠ iter k 2416838561 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1821: u = 419 + 1821*512 = 932771, B = 537276178, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 537276178 = 1 ∧ iter 99 4835485601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537276178 ↔ P 4835485601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 24232061. -/
theorem cell8_meet : iter 33 537276178 = iter 33 4835485601 := by
  decide +kernel
/-- Cell 9 at j = 1821: u = 675 + 1821*1024 = 1865379, B = 1074458386, arrivals 100/184. -/
theorem cell9_arrivals :
    iter 100 1074458386 = 1 ∧ iter 184 9670125473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074458386 ↔ P 9670125473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 183, value 2. -/
theorem cell9_meet : iter 183 1074458386 = iter 183 9670125473 := by
  decide +kernel
/-- Cell 10 at j = 1821: u = 163 + 1821*2048 = 3729571, B = 2148232978, arrivals 204/204. -/
theorem cell10_arrivals :
    iter 204 2148232978 = 1 ∧ iter 204 19334096801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2148232978 ↔ P 19334096801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 60, value 31074536. -/
theorem cell10_meet : iter 60 2148232978 = iter 60 19334096801 := by
  decide +kernel
/-- Cell 11 at j = 1821: u = 1187 + 1821*4096 = 7460003, B = 4296961810, arrivals 181/181. -/
theorem cell11_arrivals :
    iter 181 4296961810 = 1 ∧ iter 181 38672656289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4296961810 ↔ P 38672656289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 69, value 1092590. -/
theorem cell11_meet : iter 69 4296961810 = iter 69 38672656289 := by
  decide +kernel
/-- Cell 12 at j = 1821: u = 7331 + 1821*8192 = 14924963, B = 8596778770, arrivals 68/214. -/
theorem cell12_arrivals :
    iter 68 8596778770 = 1 ∧ iter 214 77371008929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8596778770 ↔ P 77371008929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 8596778770 = iter 213 77371008929 := by
  decide +kernel
/-- Cell 13 at j = 1821: u = 3235 + 1821*16384 = 29838499, B = 17186975506, arrivals 169/169. -/
theorem cell13_arrivals :
    iter 169 17186975506 = 1 ∧ iter 169 154682779553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17186975506 ↔ P 154682779553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 45987365. -/
theorem cell13_meet : iter 45 17186975506 = iter 45 154682779553 := by
  decide +kernel
/-- Cell 14 at j = 1821: u = 11427 + 1821*32768 = 59681955, B = 34376806162, arrivals 170/124. -/
theorem cell14_arrivals :
    iter 170 34376806162 = 1 ∧ iter 124 309391255457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34376806162 ↔ P 309391255457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 34376806162 = iter 169 309391255457 := by
  decide +kernel
/-- Cell 16 at j = 1821: u = 27811 + 1821*131072 = 238709923, B = 137496915730, arrivals 134/137. -/
theorem cell16_arrivals :
    iter 134 137496915730 = 1 ∧ iter 137 1237472241569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137496915730 ↔ P 1237472241569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 137496915730 ≠ iter k 1237472241569 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1821: u = 224419 + 1821*262144 = 477588643, B = 275091058450, arrivals 89/249. -/
theorem cell17_arrivals :
    iter 89 275091058450 = 1 ∧ iter 249 2475819526049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275091058450 ↔ P 2475819526049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 248, value 2. -/
theorem cell17_meet : iter 248 275091058450 = iter 248 2475819526049 := by
  decide +kernel
/-- Cell 18 at j = 1821: u = 93347 + 1821*524288 = 954821795, B = 549977354002, arrivals 128/204. -/
theorem cell18_arrivals :
    iter 128 549977354002 = 1 ∧ iter 204 4949796186017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549977354002 ↔ P 4949796186017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 549977354002 = iter 203 4949796186017 := by
  decide +kernel
/-- Cell 28 at j = 1821: u = 409824419 + 1821*452984832 = 825295203491, B = 475370037210898, arrivals 225/225. -/
theorem cell28_arrivals :
    iter 225 475370037210898 = 1 ∧ iter 225 4278330334898081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475370037210898 ↔ P 4278330334898081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 168, value 410717. -/
theorem cell28_meet : iter 168 475370037210898 = iter 168 4278330334898081 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1821: [2, 5, 6, 7, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8395282 ≠ iter k 75557537 ∧
    iter k 67131154 ≠ iter k 604180385 ∧
    iter k 134315794 ≠ iter k 1208842145 ∧
    iter k 268537618 ≠ iter k 2416838561 ∧
    iter k 137496915730 ≠ iter k 1237472241569 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1821

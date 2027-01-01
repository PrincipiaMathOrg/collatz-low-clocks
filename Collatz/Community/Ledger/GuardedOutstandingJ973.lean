set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 973.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 973, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 973 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 973.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ973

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










/-- Cell 0 at j = 973: u = 0 + 973*2 = 1946, B = 1120978, arrivals 90/163. -/
theorem cell0_arrivals :
    iter 90 1120978 = 1 ∧ iter 163 10088801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120978 ↔ P 10088801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1120978 ≠ iter k 10088801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 973: u = 1 + 973*4 = 3893, B = 2242450, arrivals 137/183. -/
theorem cell1_arrivals :
    iter 137 2242450 = 1 ∧ iter 183 20182049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2242450 ↔ P 20182049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 182, value 2. -/
theorem cell1_meet : iter 182 2242450 = iter 182 20182049 := by
  decide +kernel
/-- Cell 2 at j = 973: u = 7 + 973*8 = 7791, B = 4487698, arrivals 76/249. -/
theorem cell2_arrivals :
    iter 76 4487698 = 1 ∧ iter 249 40389281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4487698 ↔ P 40389281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4487698 ≠ iter k 40389281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 973: u = 11 + 973*16 = 15579, B = 8973586, arrivals 101/166. -/
theorem cell3_arrivals :
    iter 101 8973586 = 1 ∧ iter 166 80762273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8973586 ↔ P 80762273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8973586 ≠ iter k 80762273 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 973: u = 19 + 973*32 = 31155, B = 17945362, arrivals 102/162. -/
theorem cell4_arrivals :
    iter 102 17945362 = 1 ∧ iter 162 161508257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17945362 ↔ P 161508257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 17945362 = iter 161 161508257 := by
  decide +kernel
/-- Cell 5 at j = 973: u = 3 + 973*64 = 62275, B = 35870482, arrivals 168/111. -/
theorem cell5_arrivals :
    iter 168 35870482 = 1 ∧ iter 111 322834337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35870482 ↔ P 322834337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 35870482 ≠ iter k 322834337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 973: u = 99 + 973*128 = 124643, B = 71794450, arrivals 150/142. -/
theorem cell6_arrivals :
    iter 150 71794450 = 1 ∧ iter 142 646150049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71794450 ↔ P 646150049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 71794450 = iter 149 646150049 := by
  decide +kernel
/-- Cell 7 at j = 973: u = 35 + 973*256 = 249123, B = 143494930, arrivals 170/67. -/
theorem cell7_arrivals :
    iter 170 143494930 = 1 ∧ iter 67 1291454369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143494930 ↔ P 1291454369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 143494930 ≠ iter k 1291454369 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 973: u = 419 + 973*512 = 498595, B = 287190802, arrivals 106/163. -/
theorem cell8_arrivals :
    iter 106 287190802 = 1 ∧ iter 163 2584717217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287190802 ↔ P 2584717217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 287190802 ≠ iter k 2584717217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 973: u = 675 + 973*1024 = 997027, B = 574287634, arrivals 153/172. -/
theorem cell9_arrivals :
    iter 153 574287634 = 1 ∧ iter 172 5168588705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574287634 ↔ P 5168588705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 574287634 ≠ iter k 5168588705 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 973: u = 163 + 973*2048 = 1992867, B = 1147891474, arrivals 192/192. -/
theorem cell10_arrivals :
    iter 192 1147891474 = 1 ∧ iter 192 10331023265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1147891474 ↔ P 10331023265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 95, value 62408. -/
theorem cell10_meet : iter 95 1147891474 = iter 95 10331023265 := by
  decide +kernel
/-- Cell 11 at j = 973: u = 1187 + 973*4096 = 3986595, B = 2296278802, arrivals 212/212. -/
theorem cell11_arrivals :
    iter 212 2296278802 = 1 ∧ iter 212 20666509217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2296278802 ↔ P 20666509217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 364511. -/
theorem cell11_meet : iter 57 2296278802 = iter 57 20666509217 := by
  decide +kernel
/-- Cell 12 at j = 973: u = 7331 + 973*8192 = 7978147, B = 4595412754, arrivals 194/205. -/
theorem cell12_arrivals :
    iter 194 4595412754 = 1 ∧ iter 205 41358714785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4595412754 ↔ P 41358714785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4595412754 ≠ iter k 41358714785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 973: u = 3235 + 973*16384 = 15944867, B = 9184243474, arrivals 176/171. -/
theorem cell13_arrivals :
    iter 176 9184243474 = 1 ∧ iter 171 82658191265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9184243474 ↔ P 82658191265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9184243474 ≠ iter k 82658191265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 973: u = 11427 + 973*32768 = 31894691, B = 18371342098, arrivals 196/120. -/
theorem cell14_arrivals :
    iter 196 18371342098 = 1 ∧ iter 120 165342078881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18371342098 ↔ P 165342078881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 18371342098 = iter 195 165342078881 := by
  decide +kernel
/-- Cell 16 at j = 973: u = 27811 + 973*131072 = 127560867, B = 73475059474, arrivals 198/217. -/
theorem cell16_arrivals :
    iter 198 73475059474 = 1 ∧ iter 217 661275535265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73475059474 ↔ P 661275535265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 73475059474 ≠ iter k 661275535265 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 973: u = 224419 + 973*262144 = 255290531, B = 147047345938, arrivals 115/153. -/
theorem cell17_arrivals :
    iter 115 147047345938 = 1 ∧ iter 153 1323426113441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147047345938 ↔ P 1323426113441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 147047345938 = iter 152 1323426113441 := by
  decide +kernel
/-- Cell 18 at j = 973: u = 93347 + 973*524288 = 510225571, B = 293889928978, arrivals 181/176. -/
theorem cell18_arrivals :
    iter 181 293889928978 = 1 ∧ iter 176 2645009360801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293889928978 ↔ P 2645009360801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 293889928978 ≠ iter k 2645009360801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 973: u = 409824419 + 973*452984832 = 441164065955, B = 254110501990162, arrivals 113/270. -/
theorem cell28_arrivals :
    iter 113 254110501990162 = 1 ∧ iter 270 2286994517911457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254110501990162 ↔ P 2286994517911457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 254110501990162 ≠ iter k 2286994517911457 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 973: [0, 2, 3, 5, 7, 8, 9, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1120978 ≠ iter k 10088801 ∧
    iter k 4487698 ≠ iter k 40389281 ∧
    iter k 8973586 ≠ iter k 80762273 ∧
    iter k 35870482 ≠ iter k 322834337 ∧
    iter k 143494930 ≠ iter k 1291454369 ∧
    iter k 287190802 ≠ iter k 2584717217 ∧
    iter k 574287634 ≠ iter k 5168588705 ∧
    iter k 4595412754 ≠ iter k 41358714785 ∧
    iter k 9184243474 ≠ iter k 82658191265 ∧
    iter k 73475059474 ≠ iter k 661275535265 ∧
    iter k 293889928978 ≠ iter k 2645009360801 ∧
    iter k 254110501990162 ≠ iter k 2286994517911457 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ973

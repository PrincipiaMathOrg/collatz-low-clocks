set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 851.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 851, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 851 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 851.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ851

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










/-- Cell 0 at j = 851: u = 0 + 851*2 = 1702, B = 980434, arrivals 63/177. -/
theorem cell0_arrivals :
    iter 63 980434 = 1 ∧ iter 177 8823905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980434 ↔ P 8823905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 176, value 2. -/
theorem cell0_meet : iter 176 980434 = iter 176 8823905 := by
  decide +kernel
/-- Cell 1 at j = 851: u = 1 + 851*4 = 3405, B = 1961362, arrivals 67/121. -/
theorem cell1_arrivals :
    iter 67 1961362 = 1 ∧ iter 121 17652257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1961362 ↔ P 17652257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 1961362 = iter 120 17652257 := by
  decide +kernel
/-- Cell 2 at j = 851: u = 7 + 851*8 = 6815, B = 3925522, arrivals 103/103. -/
theorem cell2_arrivals :
    iter 103 3925522 = 1 ∧ iter 103 35329697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3925522 ↔ P 35329697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 85, value 101. -/
theorem cell2_meet : iter 85 3925522 = iter 85 35329697 := by
  decide +kernel
/-- Cell 3 at j = 851: u = 11 + 851*16 = 13627, B = 7849234, arrivals 104/104. -/
theorem cell3_arrivals :
    iter 104 7849234 = 1 ∧ iter 104 70643105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7849234 ↔ P 70643105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 94511. -/
theorem cell3_meet : iter 46 7849234 = iter 46 70643105 := by
  decide +kernel
/-- Cell 4 at j = 851: u = 19 + 851*32 = 27251, B = 15696658, arrivals 254/143. -/
theorem cell4_arrivals :
    iter 254 15696658 = 1 ∧ iter 143 141269921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15696658 ↔ P 141269921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15696658 ≠ iter k 141269921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 851: u = 3 + 851*64 = 54467, B = 31373074, arrivals 171/171. -/
theorem cell5_arrivals :
    iter 171 31373074 = 1 ∧ iter 171 282357665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31373074 ↔ P 282357665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 82, value 57503. -/
theorem cell5_meet : iter 82 31373074 = iter 82 282357665 := by
  decide +kernel
/-- Cell 6 at j = 851: u = 99 + 851*128 = 109027, B = 62799634, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 62799634 = 1 ∧ iter 107 565196705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62799634 ↔ P 565196705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 22658960. -/
theorem cell6_meet : iter 30 62799634 = iter 30 565196705 := by
  decide +kernel
/-- Cell 7 at j = 851: u = 35 + 851*256 = 217891, B = 125505298, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 125505298 = 1 ∧ iter 108 1129547681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125505298 ↔ P 1129547681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 42405869. -/
theorem cell7_meet : iter 19 125505298 = iter 19 1129547681 := by
  decide +kernel
/-- Cell 8 at j = 851: u = 419 + 851*512 = 436131, B = 251211538, arrivals 109/128. -/
theorem cell8_arrivals :
    iter 109 251211538 = 1 ∧ iter 128 2260903841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251211538 ↔ P 2260903841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 251211538 ≠ iter k 2260903841 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 851: u = 675 + 851*1024 = 872099, B = 502329106, arrivals 75/259. -/
theorem cell9_arrivals :
    iter 75 502329106 = 1 ∧ iter 259 4520961953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502329106 ↔ P 4520961953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 258, value 2. -/
theorem cell9_meet : iter 258 502329106 = iter 258 4520961953 := by
  decide +kernel
/-- Cell 10 at j = 851: u = 163 + 851*2048 = 1743011, B = 1003974418, arrivals 111/92. -/
theorem cell10_arrivals :
    iter 111 1003974418 = 1 ∧ iter 92 9035769761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003974418 ↔ P 9035769761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1003974418 ≠ iter k 9035769761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 851: u = 1187 + 851*4096 = 3486883, B = 2008444690, arrivals 115/112. -/
theorem cell11_arrivals :
    iter 115 2008444690 = 1 ∧ iter 112 18076002209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2008444690 ↔ P 18076002209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2008444690 ≠ iter k 18076002209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 851: u = 7331 + 851*8192 = 6978723, B = 4019744530, arrivals 140/216. -/
theorem cell12_arrivals :
    iter 140 4019744530 = 1 ∧ iter 216 36177700769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4019744530 ↔ P 36177700769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 4019744530 = iter 215 36177700769 := by
  decide +kernel
/-- Cell 13 at j = 851: u = 3235 + 851*16384 = 13946019, B = 8032907026, arrivals 179/217. -/
theorem cell13_arrivals :
    iter 179 8032907026 = 1 ∧ iter 217 72296163233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8032907026 ↔ P 72296163233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 8032907026 = iter 216 72296163233 := by
  decide +kernel
/-- Cell 14 at j = 851: u = 11427 + 851*32768 = 27896995, B = 16068669202, arrivals 145/115. -/
theorem cell14_arrivals :
    iter 145 16068669202 = 1 ∧ iter 115 144618022817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16068669202 ↔ P 144618022817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 144, value 2. -/
theorem cell14_meet : iter 144 16068669202 = iter 144 144618022817 := by
  decide +kernel
/-- Cell 16 at j = 851: u = 27811 + 851*131072 = 111570083, B = 64264367890, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 64264367890 = 1 ∧ iter 182 578379311009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64264367890 ↔ P 578379311009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 286264793. -/
theorem cell16_meet : iter 30 64264367890 = iter 30 578379311009 := by
  decide +kernel
/-- Cell 17 at j = 851: u = 224419 + 851*262144 = 223308963, B = 128625962770, arrivals 183/197. -/
theorem cell17_arrivals :
    iter 183 128625962770 = 1 ∧ iter 197 1157633664929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128625962770 ↔ P 1157633664929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 128625962770 = iter 196 1157633664929 := by
  decide +kernel
/-- Cell 18 at j = 851: u = 93347 + 851*524288 = 446262435, B = 257047162642, arrivals 119/168. -/
theorem cell18_arrivals :
    iter 119 257047162642 = 1 ∧ iter 168 2313424463777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257047162642 ↔ P 2313424463777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 257047162642 ≠ iter k 2313424463777 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 851: u = 409824419 + 851*452984832 = 385899916451, B = 222278351875858, arrivals 208/330. -/
theorem cell28_arrivals :
    iter 208 222278351875858 = 1 ∧ iter 330 2000505166882721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222278351875858 ↔ P 2000505166882721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 329, value 2. -/
theorem cell28_meet : iter 329 222278351875858 = iter 329 2000505166882721 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 851: [4, 8, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15696658 ≠ iter k 141269921 ∧
    iter k 251211538 ≠ iter k 2260903841 ∧
    iter k 1003974418 ≠ iter k 9035769761 ∧
    iter k 2008444690 ≠ iter k 18076002209 ∧
    iter k 257047162642 ≠ iter k 2313424463777 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ851

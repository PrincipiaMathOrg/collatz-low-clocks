set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2467.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2467, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2467 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2467.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2467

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










/-- Cell 0 at j = 2467: u = 0 + 2467*2 = 4934, B = 2842066, arrivals 69/169. -/
theorem cell0_arrivals :
    iter 69 2842066 = 1 ∧ iter 169 25578593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2842066 ↔ P 25578593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2842066 = iter 168 25578593 := by
  decide +kernel
/-- Cell 1 at j = 2467: u = 1 + 2467*4 = 9869, B = 5684626, arrivals 94/86. -/
theorem cell1_arrivals :
    iter 94 5684626 = 1 ∧ iter 86 51161633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5684626 ↔ P 51161633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 2. -/
theorem cell1_meet : iter 93 5684626 = iter 93 51161633 := by
  decide +kernel
/-- Cell 2 at j = 2467: u = 7 + 2467*8 = 19743, B = 11372050, arrivals 122/103. -/
theorem cell2_arrivals :
    iter 122 11372050 = 1 ∧ iter 103 102348449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11372050 ↔ P 102348449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11372050 ≠ iter k 102348449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2467: u = 11 + 2467*16 = 39483, B = 22742290, arrivals 172/104. -/
theorem cell3_arrivals :
    iter 172 22742290 = 1 ∧ iter 104 204680609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22742290 ↔ P 204680609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 22742290 = iter 171 204680609 := by
  decide +kernel
/-- Cell 4 at j = 2467: u = 19 + 2467*32 = 78963, B = 45482770, arrivals 135/73. -/
theorem cell4_arrivals :
    iter 135 45482770 = 1 ∧ iter 73 409344929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45482770 ↔ P 409344929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 134, value 2. -/
theorem cell4_meet : iter 134 45482770 = iter 134 409344929 := by
  decide +kernel
/-- Cell 5 at j = 2467: u = 3 + 2467*64 = 157891, B = 90945298, arrivals 90/117. -/
theorem cell5_arrivals :
    iter 90 90945298 = 1 ∧ iter 117 818507681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90945298 ↔ P 818507681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 90945298 ≠ iter k 818507681 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2467: u = 99 + 2467*128 = 315875, B = 181944082, arrivals 175/91. -/
theorem cell6_arrivals :
    iter 175 181944082 = 1 ∧ iter 91 1637496737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181944082 ↔ P 1637496737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 181944082 = iter 174 1637496737 := by
  decide +kernel
/-- Cell 7 at j = 2467: u = 35 + 2467*256 = 631587, B = 363794194, arrivals 165/92. -/
theorem cell7_arrivals :
    iter 165 363794194 = 1 ∧ iter 92 3274147745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363794194 ↔ P 3274147745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 363794194 ≠ iter k 3274147745 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2467: u = 419 + 2467*512 = 1263523, B = 727789330, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 727789330 = 1 ∧ iter 93 6550103969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727789330 ↔ P 6550103969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 56, value 231059. -/
theorem cell8_meet : iter 56 727789330 = iter 56 6550103969 := by
  decide +kernel
/-- Cell 9 at j = 2467: u = 675 + 2467*1024 = 2526883, B = 1455484690, arrivals 110/94. -/
theorem cell9_arrivals :
    iter 110 1455484690 = 1 ∧ iter 94 13099362209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1455484690 ↔ P 13099362209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 109, value 2. -/
theorem cell9_meet : iter 109 1455484690 = iter 109 13099362209 := by
  decide +kernel
/-- Cell 10 at j = 2467: u = 163 + 2467*2048 = 5052579, B = 2910285586, arrivals 179/111. -/
theorem cell10_arrivals :
    iter 179 2910285586 = 1 ∧ iter 111 26192570273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2910285586 ↔ P 26192570273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2910285586 = iter 178 26192570273 := by
  decide +kernel
/-- Cell 11 at j = 2467: u = 1187 + 2467*4096 = 10106019, B = 5821067026, arrivals 161/180. -/
theorem cell11_arrivals :
    iter 161 5821067026 = 1 ∧ iter 180 52389603233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5821067026 ↔ P 52389603233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5821067026 ≠ iter k 52389603233 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2467: u = 7331 + 2467*8192 = 20216995, B = 11644989202, arrivals 162/162. -/
theorem cell12_arrivals :
    iter 162 11644989202 = 1 ∧ iter 162 104804902817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11644989202 ↔ P 104804902817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 52, value 6572522. -/
theorem cell12_meet : iter 52 11644989202 = iter 52 104804902817 := by
  decide +kernel
/-- Cell 13 at j = 2467: u = 3235 + 2467*16384 = 40422563, B = 23283396370, arrivals 98/217. -/
theorem cell13_arrivals :
    iter 98 23283396370 = 1 ∧ iter 217 209550567329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23283396370 ↔ P 209550567329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23283396370 ≠ iter k 209550567329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2467: u = 11427 + 2467*32768 = 80850083, B = 46569647890, arrivals 172/172. -/
theorem cell14_arrivals :
    iter 172 46569647890 = 1 ∧ iter 172 419126831009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46569647890 ↔ P 419126831009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 91, value 6176. -/
theorem cell14_meet : iter 91 46569647890 = iter 91 419126831009 := by
  decide +kernel
/-- Cell 16 at j = 2467: u = 27811 + 2467*131072 = 323382435, B = 186268282642, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 186268282642 = 1 ∧ iter 169 1676414543777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186268282642 ↔ P 1676414543777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 553153097. -/
theorem cell16_meet : iter 29 186268282642 = iter 29 1676414543777 := by
  decide +kernel
/-- Cell 17 at j = 2467: u = 224419 + 2467*262144 = 646933667, B = 372633792274, arrivals 156/194. -/
theorem cell17_arrivals :
    iter 156 372633792274 = 1 ∧ iter 194 3353704130465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372633792274 ↔ P 3353704130465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 372633792274 = iter 193 3353704130465 := by
  decide +kernel
/-- Cell 18 at j = 2467: u = 93347 + 2467*524288 = 1293511843, B = 745062821650, arrivals 157/187. -/
theorem cell18_arrivals :
    iter 157 745062821650 = 1 ∧ iter 187 6705565394849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745062821650 ↔ P 6705565394849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 745062821650 = iter 186 6705565394849 := by
  decide +kernel
/-- Cell 28 at j = 2467: u = 409824419 + 2467*452984832 = 1117923404963, B = 643923881258770, arrivals 200/260. -/
theorem cell28_arrivals :
    iter 200 643923881258770 = 1 ∧ iter 260 5795314931328929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643923881258770 ↔ P 5795314931328929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 259, value 2. -/
theorem cell28_meet : iter 259 643923881258770 = iter 259 5795314931328929 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2467: [2, 5, 7, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11372050 ≠ iter k 102348449 ∧
    iter k 90945298 ≠ iter k 818507681 ∧
    iter k 363794194 ≠ iter k 3274147745 ∧
    iter k 5821067026 ≠ iter k 52389603233 ∧
    iter k 23283396370 ≠ iter k 209550567329 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2467

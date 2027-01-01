set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 87.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 87, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 87 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 87.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ87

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










/-- Cell 0 at j = 87: u = 0 + 87*2 = 174, B = 100306, arrivals 61/77. -/
theorem cell0_arrivals :
    iter 61 100306 = 1 ∧ iter 77 902753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100306 ↔ P 902753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 76, value 2. -/
theorem cell0_meet : iter 76 100306 = iter 76 902753 := by
  decide +kernel
/-- Cell 1 at j = 87: u = 1 + 87*4 = 349, B = 201106, arrivals 105/94. -/
theorem cell1_arrivals :
    iter 105 201106 = 1 ∧ iter 94 1809953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201106 ↔ P 1809953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 201106 ≠ iter k 1809953 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 87: u = 7 + 87*8 = 703, B = 405010, arrivals 76/76. -/
theorem cell2_arrivals :
    iter 76 405010 = 1 ∧ iter 76 3645089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405010 ↔ P 3645089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 25, value 173198. -/
theorem cell2_meet : iter 25 405010 = iter 25 3645089 := by
  decide +kernel
/-- Cell 3 at j = 87: u = 11 + 87*16 = 1403, B = 808210, arrivals 134/77. -/
theorem cell3_arrivals :
    iter 134 808210 = 1 ∧ iter 77 7273889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808210 ↔ P 7273889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 808210 ≠ iter k 7273889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 87: u = 19 + 87*32 = 2803, B = 1614610, arrivals 135/192. -/
theorem cell4_arrivals :
    iter 135 1614610 = 1 ∧ iter 192 14531489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1614610 ↔ P 14531489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1614610 ≠ iter k 14531489 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 87: u = 3 + 87*64 = 5571, B = 3208978, arrivals 82/82. -/
theorem cell5_arrivals :
    iter 82 3208978 = 1 ∧ iter 82 28880801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3208978 ↔ P 28880801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 144731. -/
theorem cell5_meet : iter 33 3208978 = iter 33 28880801 := by
  decide +kernel
/-- Cell 6 at j = 87: u = 99 + 87*128 = 11235, B = 6471442, arrivals 183/80. -/
theorem cell6_arrivals :
    iter 183 6471442 = 1 ∧ iter 80 58242977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6471442 ↔ P 58242977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 6471442 ≠ iter k 58242977 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 87: u = 35 + 87*256 = 22307, B = 12848914, arrivals 168/68. -/
theorem cell7_arrivals :
    iter 168 12848914 = 1 ∧ iter 68 115640225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12848914 ↔ P 115640225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 167, value 2. -/
theorem cell7_meet : iter 167 12848914 = iter 167 115640225 := by
  decide +kernel
/-- Cell 8 at j = 87: u = 419 + 87*512 = 44963, B = 25898770, arrivals 112/150. -/
theorem cell8_arrivals :
    iter 112 25898770 = 1 ∧ iter 150 233088929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25898770 ↔ P 233088929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 149, value 2. -/
theorem cell8_meet : iter 149 25898770 = iter 149 233088929 := by
  decide +kernel
/-- Cell 9 at j = 87: u = 675 + 87*1024 = 89763, B = 51703570, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 51703570 = 1 ∧ iter 135 465332129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51703570 ↔ P 465332129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 1381880. -/
theorem cell9_meet : iter 29 51703570 = iter 29 465332129 := by
  decide +kernel
/-- Cell 10 at j = 87: u = 163 + 87*2048 = 178339, B = 102723346, arrivals 103/171. -/
theorem cell10_arrivals :
    iter 103 102723346 = 1 ∧ iter 171 924510113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102723346 ↔ P 924510113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 102723346 = iter 170 924510113 := by
  decide +kernel
/-- Cell 11 at j = 87: u = 1187 + 87*4096 = 357539, B = 205942546, arrivals 104/199. -/
theorem cell11_arrivals :
    iter 104 205942546 = 1 ∧ iter 199 1853482913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205942546 ↔ P 1853482913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 205942546 ≠ iter k 1853482913 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 87: u = 7331 + 87*8192 = 720035, B = 414740242, arrivals 86/154. -/
theorem cell12_arrivals :
    iter 86 414740242 = 1 ∧ iter 154 3732662177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414740242 ↔ P 3732662177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 414740242 = iter 153 3732662177 := by
  decide +kernel
/-- Cell 13 at j = 87: u = 3235 + 87*16384 = 1428643, B = 822898450, arrivals 106/174. -/
theorem cell13_arrivals :
    iter 106 822898450 = 1 ∧ iter 174 7406086049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822898450 ↔ P 7406086049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 822898450 = iter 173 7406086049 := by
  decide +kernel
/-- Cell 14 at j = 87: u = 11427 + 87*32768 = 2862243, B = 1648652050, arrivals 110/210. -/
theorem cell14_arrivals :
    iter 110 1648652050 = 1 ∧ iter 210 14837868449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1648652050 ↔ P 14837868449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 1648652050 = iter 209 14837868449 := by
  decide +kernel
/-- Cell 16 at j = 87: u = 27811 + 87*131072 = 11431075, B = 6584299282, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 6584299282 = 1 ∧ iter 139 59258693537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6584299282 ↔ P 59258693537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 67, value 27560. -/
theorem cell16_meet : iter 67 6584299282 = iter 67 59258693537 := by
  decide +kernel
/-- Cell 17 at j = 87: u = 224419 + 87*262144 = 23030947, B = 13265825554, arrivals 94/129. -/
theorem cell17_arrivals :
    iter 94 13265825554 = 1 ∧ iter 129 119392429985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13265825554 ↔ P 119392429985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 13265825554 ≠ iter k 119392429985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 87: u = 93347 + 87*524288 = 45706403, B = 26326888210, arrivals 103/252. -/
theorem cell18_arrivals :
    iter 103 26326888210 = 1 ∧ iter 252 236941993889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26326888210 ↔ P 236941993889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 26326888210 ≠ iter k 236941993889 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 87: u = 409824419 + 87*452984832 = 39819504803, B = 22936034766610, arrivals 149/149. -/
theorem cell28_arrivals :
    iter 149 22936034766610 = 1 ∧ iter 149 206424312899489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22936034766610 ↔ P 206424312899489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 40913452856. -/
theorem cell28_meet : iter 44 22936034766610 = iter 44 206424312899489 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 87: [1, 3, 4, 6, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 201106 ≠ iter k 1809953 ∧
    iter k 808210 ≠ iter k 7273889 ∧
    iter k 1614610 ≠ iter k 14531489 ∧
    iter k 6471442 ≠ iter k 58242977 ∧
    iter k 205942546 ≠ iter k 1853482913 ∧
    iter k 13265825554 ≠ iter k 119392429985 ∧
    iter k 26326888210 ≠ iter k 236941993889 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ87

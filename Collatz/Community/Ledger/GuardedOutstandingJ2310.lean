set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2310.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2310, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2310 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2310.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2310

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










/-- Cell 0 at j = 2310: u = 0 + 2310*2 = 4620, B = 2661202, arrivals 85/96. -/
theorem cell0_arrivals :
    iter 85 2661202 = 1 ∧ iter 96 23950817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2661202 ↔ P 23950817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2661202 ≠ iter k 23950817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2310: u = 1 + 2310*4 = 9241, B = 5322898, arrivals 105/86. -/
theorem cell1_arrivals :
    iter 105 5322898 = 1 ∧ iter 86 47906081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5322898 ↔ P 47906081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5322898 ≠ iter k 47906081 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2310: u = 7 + 2310*8 = 18487, B = 10648594, arrivals 82/114. -/
theorem cell2_arrivals :
    iter 82 10648594 = 1 ∧ iter 114 95837345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10648594 ↔ P 95837345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 2. -/
theorem cell2_meet : iter 113 10648594 = iter 113 95837345 := by
  decide +kernel
/-- Cell 3 at j = 2310: u = 11 + 2310*16 = 36971, B = 21295378, arrivals 83/183. -/
theorem cell3_arrivals :
    iter 83 21295378 = 1 ∧ iter 183 191658401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21295378 ↔ P 191658401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 182, value 2. -/
theorem cell3_meet : iter 182 21295378 = iter 182 191658401 := by
  decide +kernel
/-- Cell 4 at j = 2310: u = 19 + 2310*32 = 73939, B = 42588946, arrivals 116/184. -/
theorem cell4_arrivals :
    iter 116 42588946 = 1 ∧ iter 184 383300513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42588946 ↔ P 383300513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 42588946 = iter 183 383300513 := by
  decide +kernel
/-- Cell 5 at j = 2310: u = 3 + 2310*64 = 147843, B = 85157650, arrivals 101/90. -/
theorem cell5_arrivals :
    iter 101 85157650 = 1 ∧ iter 90 766418849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85157650 ↔ P 766418849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85157650 ≠ iter k 766418849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2310: u = 99 + 2310*128 = 295779, B = 170368786, arrivals 102/148. -/
theorem cell6_arrivals :
    iter 102 170368786 = 1 ∧ iter 148 1533319073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170368786 ↔ P 1533319073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 147, value 2. -/
theorem cell6_meet : iter 147 170368786 = iter 147 1533319073 := by
  decide +kernel
/-- Cell 7 at j = 2310: u = 35 + 2310*256 = 591395, B = 340643602, arrivals 187/73. -/
theorem cell7_arrivals :
    iter 187 340643602 = 1 ∧ iter 73 3065792417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340643602 ↔ P 3065792417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 186, value 2. -/
theorem cell7_meet : iter 186 340643602 = iter 186 3065792417 := by
  decide +kernel
/-- Cell 8 at j = 2310: u = 419 + 2310*512 = 1183139, B = 681488146, arrivals 120/169. -/
theorem cell8_arrivals :
    iter 120 681488146 = 1 ∧ iter 169 6133393313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681488146 ↔ P 6133393313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 681488146 ≠ iter k 6133393313 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2310: u = 675 + 2310*1024 = 2366115, B = 1362882322, arrivals 121/170. -/
theorem cell9_arrivals :
    iter 121 1362882322 = 1 ∧ iter 170 12265940897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1362882322 ↔ P 12265940897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1362882322 ≠ iter k 12265940897 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2310: u = 163 + 2310*2048 = 4731043, B = 2725080850, arrivals 95/106. -/
theorem cell10_arrivals :
    iter 95 2725080850 = 1 ∧ iter 106 24525727649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2725080850 ↔ P 24525727649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2725080850 ≠ iter k 24525727649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2310: u = 1187 + 2310*4096 = 9462947, B = 5450657554, arrivals 153/107. -/
theorem cell11_arrivals :
    iter 153 5450657554 = 1 ∧ iter 107 49055917985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5450657554 ↔ P 49055917985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 152, value 2. -/
theorem cell11_meet : iter 152 5450657554 = iter 152 49055917985 := by
  decide +kernel
/-- Cell 12 at j = 2310: u = 7331 + 2310*8192 = 18930851, B = 10904170258, arrivals 92/162. -/
theorem cell12_arrivals :
    iter 92 10904170258 = 1 ∧ iter 162 98137532321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10904170258 ↔ P 98137532321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 10904170258 = iter 161 98137532321 := by
  decide +kernel
/-- Cell 13 at j = 2310: u = 3235 + 2310*16384 = 37850275, B = 21801758482, arrivals 266/266. -/
theorem cell13_arrivals :
    iter 266 21801758482 = 1 ∧ iter 266 196215826337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21801758482 ↔ P 196215826337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 47. -/
theorem cell13_meet : iter 200 21801758482 = iter 200 196215826337 := by
  decide +kernel
/-- Cell 14 at j = 2310: u = 11427 + 2310*32768 = 75705507, B = 43606372114, arrivals 183/194. -/
theorem cell14_arrivals :
    iter 183 43606372114 = 1 ∧ iter 194 392457349025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43606372114 ↔ P 392457349025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43606372114 ≠ iter k 392457349025 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2310: u = 27811 + 2310*131072 = 302804131, B = 174415179538, arrivals 128/196. -/
theorem cell16_arrivals :
    iter 128 174415179538 = 1 ∧ iter 196 1569736615841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174415179538 ↔ P 1569736615841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 195, value 2. -/
theorem cell16_meet : iter 195 174415179538 = iter 195 1569736615841 := by
  decide +kernel
/-- Cell 17 at j = 2310: u = 224419 + 2310*262144 = 605777059, B = 348927586066, arrivals 197/335. -/
theorem cell17_arrivals :
    iter 197 348927586066 = 1 ∧ iter 335 3140348274593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348927586066 ↔ P 3140348274593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 334, value 2. -/
theorem cell17_meet : iter 334 348927586066 = iter 334 3140348274593 := by
  decide +kernel
/-- Cell 18 at j = 2310: u = 93347 + 2310*524288 = 1211198627, B = 697650409234, arrivals 198/198. -/
theorem cell18_arrivals :
    iter 198 697650409234 = 1 ∧ iter 198 6278853683105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697650409234 ↔ P 6278853683105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 97, value 9482285. -/
theorem cell18_meet : iter 97 697650409234 = iter 97 6278853683105 := by
  decide +kernel
/-- Cell 28 at j = 2310: u = 409824419 + 2310*452984832 = 1046804786339, B = 602959556931346, arrivals 203/241. -/
theorem cell28_arrivals :
    iter 203 602959556931346 = 1 ∧ iter 241 5426636012382113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602959556931346 ↔ P 5426636012382113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 240, value 2. -/
theorem cell28_meet : iter 240 602959556931346 = iter 240 5426636012382113 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2310: [0, 1, 5, 8, 9, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2661202 ≠ iter k 23950817 ∧
    iter k 5322898 ≠ iter k 47906081 ∧
    iter k 85157650 ≠ iter k 766418849 ∧
    iter k 681488146 ≠ iter k 6133393313 ∧
    iter k 1362882322 ≠ iter k 12265940897 ∧
    iter k 2725080850 ≠ iter k 24525727649 ∧
    iter k 43606372114 ≠ iter k 392457349025 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2310

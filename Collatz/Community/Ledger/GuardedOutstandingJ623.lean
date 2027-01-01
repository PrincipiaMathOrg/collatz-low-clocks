set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 623.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 623, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 623 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 623.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ623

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










/-- Cell 0 at j = 623: u = 0 + 623*2 = 1246, B = 717778, arrivals 110/137. -/
theorem cell0_arrivals :
    iter 110 717778 = 1 ∧ iter 137 6460001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717778 ↔ P 6460001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 717778 ≠ iter k 6460001 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 623: u = 1 + 623*4 = 2493, B = 1436050, arrivals 54/81. -/
theorem cell1_arrivals :
    iter 54 1436050 = 1 ∧ iter 81 12924449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1436050 ↔ P 12924449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1436050 ≠ iter k 12924449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 623: u = 7 + 623*8 = 4991, B = 2874898, arrivals 204/204. -/
theorem cell2_arrivals :
    iter 204 2874898 = 1 ∧ iter 204 25874081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2874898 ↔ P 25874081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 184619. -/
theorem cell2_meet : iter 42 2874898 = iter 42 25874081 := by
  decide +kernel
/-- Cell 3 at j = 623: u = 11 + 623*16 = 9979, B = 5747986, arrivals 113/140. -/
theorem cell3_arrivals :
    iter 113 5747986 = 1 ∧ iter 140 51731873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5747986 ↔ P 51731873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5747986 ≠ iter k 51731873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 623: u = 19 + 623*32 = 19955, B = 11494162, arrivals 84/87. -/
theorem cell4_arrivals :
    iter 84 11494162 = 1 ∧ iter 87 103447457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11494162 ↔ P 103447457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11494162 ≠ iter k 103447457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 623: u = 3 + 623*64 = 39875, B = 22968082, arrivals 115/153. -/
theorem cell5_arrivals :
    iter 115 22968082 = 1 ∧ iter 153 206712737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22968082 ↔ P 206712737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 22968082 = iter 152 206712737 := by
  decide +kernel
/-- Cell 6 at j = 623: u = 99 + 623*128 = 79843, B = 45989650, arrivals 143/89. -/
theorem cell6_arrivals :
    iter 143 45989650 = 1 ∧ iter 89 413906849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45989650 ↔ P 413906849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 45989650 = iter 142 413906849 := by
  decide +kernel
/-- Cell 7 at j = 623: u = 35 + 623*256 = 159523, B = 91885330, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 91885330 = 1 ∧ iter 163 826967969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91885330 ↔ P 826967969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 20697545. -/
theorem cell7_meet : iter 18 91885330 = iter 18 826967969 := by
  decide +kernel
/-- Cell 8 at j = 623: u = 419 + 623*512 = 319395, B = 183971602, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 183971602 = 1 ∧ iter 126 1655744417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183971602 ↔ P 1655744417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 95, value 371. -/
theorem cell8_meet : iter 95 183971602 = iter 95 1655744417 := by
  decide +kernel
/-- Cell 9 at j = 623: u = 675 + 623*1024 = 638627, B = 367849234, arrivals 92/119. -/
theorem cell9_arrivals :
    iter 92 367849234 = 1 ∧ iter 119 3310643105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367849234 ↔ P 3310643105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 367849234 ≠ iter k 3310643105 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 623: u = 163 + 623*2048 = 1276067, B = 735014674, arrivals 147/147. -/
theorem cell10_arrivals :
    iter 147 735014674 = 1 ∧ iter 147 6615132065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735014674 ↔ P 6615132065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 20. -/
theorem cell10_meet : iter 141 735014674 = iter 141 6615132065 := by
  decide +kernel
/-- Cell 11 at j = 623: u = 1187 + 623*4096 = 2552995, B = 1470525202, arrivals 129/143. -/
theorem cell11_arrivals :
    iter 129 1470525202 = 1 ∧ iter 143 13234726817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1470525202 ↔ P 13234726817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 142, value 2. -/
theorem cell11_meet : iter 142 1470525202 = iter 142 13234726817 := by
  decide +kernel
/-- Cell 12 at j = 623: u = 7331 + 623*8192 = 5110947, B = 2943905554, arrivals 149/206. -/
theorem cell12_arrivals :
    iter 149 2943905554 = 1 ∧ iter 206 26495149985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2943905554 ↔ P 26495149985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2943905554 ≠ iter k 26495149985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 623: u = 3235 + 623*16384 = 10210467, B = 5881229074, arrivals 131/150. -/
theorem cell13_arrivals :
    iter 131 5881229074 = 1 ∧ iter 150 52931061665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5881229074 ↔ P 52931061665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5881229074 ≠ iter k 52931061665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 623: u = 11427 + 623*32768 = 20425891, B = 11765313298, arrivals 132/235. -/
theorem cell14_arrivals :
    iter 132 11765313298 = 1 ∧ iter 235 105887819681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11765313298 ↔ P 105887819681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11765313298 ≠ iter k 105887819681 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 623: u = 27811 + 623*131072 = 81685667, B = 47050944274, arrivals 172/134. -/
theorem cell16_arrivals :
    iter 172 47050944274 = 1 ∧ iter 134 423458498465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47050944274 ↔ P 423458498465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 171, value 2. -/
theorem cell16_meet : iter 171 47050944274 = iter 171 423458498465 := by
  decide +kernel
/-- Cell 17 at j = 623: u = 224419 + 623*262144 = 163540131, B = 94199115538, arrivals 173/173. -/
theorem cell17_arrivals :
    iter 173 94199115538 = 1 ∧ iter 173 847792039841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94199115538 ↔ P 847792039841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 36, value 19669160. -/
theorem cell17_meet : iter 36 94199115538 = iter 36 847792039841 := by
  decide +kernel
/-- Cell 18 at j = 623: u = 93347 + 623*524288 = 326724771, B = 188193468178, arrivals 150/128. -/
theorem cell18_arrivals :
    iter 150 188193468178 = 1 ∧ iter 128 1693741213601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188193468178 ↔ P 1693741213601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 2. -/
theorem cell18_meet : iter 149 188193468178 = iter 149 1693741213601 := by
  decide +kernel
/-- Cell 28 at j = 623: u = 409824419 + 623*452984832 = 282619374755, B = 162788759858962, arrivals 171/255. -/
theorem cell28_arrivals :
    iter 171 162788759858962 = 1 ∧ iter 255 1465098838730657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162788759858962 ↔ P 1465098838730657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 254, value 2. -/
theorem cell28_meet : iter 254 162788759858962 = iter 254 1465098838730657 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 623: [0, 1, 3, 4, 9, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 717778 ≠ iter k 6460001 ∧
    iter k 1436050 ≠ iter k 12924449 ∧
    iter k 5747986 ≠ iter k 51731873 ∧
    iter k 11494162 ≠ iter k 103447457 ∧
    iter k 367849234 ≠ iter k 3310643105 ∧
    iter k 2943905554 ≠ iter k 26495149985 ∧
    iter k 5881229074 ≠ iter k 52931061665 ∧
    iter k 11765313298 ≠ iter k 105887819681 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ623

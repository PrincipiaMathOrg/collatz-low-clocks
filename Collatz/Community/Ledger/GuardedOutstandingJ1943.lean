set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1943.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1943, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1943 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1943.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1943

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










/-- Cell 0 at j = 1943: u = 0 + 1943*2 = 3886, B = 2238418, arrivals 80/99. -/
theorem cell0_arrivals :
    iter 80 2238418 = 1 ∧ iter 99 20145761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2238418 ↔ P 20145761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2238418 ≠ iter k 20145761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1943: u = 1 + 1943*4 = 7773, B = 4477330, arrivals 46/138. -/
theorem cell1_arrivals :
    iter 46 4477330 = 1 ∧ iter 138 40295969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4477330 ↔ P 40295969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 4477330 = iter 137 40295969 := by
  decide +kernel
/-- Cell 2 at j = 1943: u = 7 + 1943*8 = 15551, B = 8957458, arrivals 166/82. -/
theorem cell2_arrivals :
    iter 166 8957458 = 1 ∧ iter 82 80617121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8957458 ↔ P 80617121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 165, value 2. -/
theorem cell2_meet : iter 165 8957458 = iter 165 80617121 := by
  decide +kernel
/-- Cell 3 at j = 1943: u = 11 + 1943*16 = 31099, B = 17913106, arrivals 110/162. -/
theorem cell3_arrivals :
    iter 110 17913106 = 1 ∧ iter 162 161217953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17913106 ↔ P 161217953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 17913106 = iter 161 161217953 := by
  decide +kernel
/-- Cell 4 at j = 1943: u = 19 + 1943*32 = 62195, B = 35824402, arrivals 114/111. -/
theorem cell4_arrivals :
    iter 114 35824402 = 1 ∧ iter 111 322419617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35824402 ↔ P 322419617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35824402 ≠ iter k 322419617 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1943: u = 3 + 1943*64 = 124355, B = 71628562, arrivals 169/85. -/
theorem cell5_arrivals :
    iter 169 71628562 = 1 ∧ iter 85 644657057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71628562 ↔ P 644657057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 168, value 2. -/
theorem cell5_meet : iter 168 71628562 = iter 168 644657057 := by
  decide +kernel
/-- Cell 6 at j = 1943: u = 99 + 1943*128 = 248803, B = 143310610, arrivals 170/113. -/
theorem cell6_arrivals :
    iter 170 143310610 = 1 ∧ iter 113 1289795489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143310610 ↔ P 1289795489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 143310610 ≠ iter k 1289795489 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1943: u = 35 + 1943*256 = 497443, B = 286527250, arrivals 152/190. -/
theorem cell7_arrivals :
    iter 152 286527250 = 1 ∧ iter 190 2578745249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286527250 ↔ P 2578745249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 189, value 2. -/
theorem cell7_meet : iter 189 286527250 = iter 189 2578745249 := by
  decide +kernel
/-- Cell 8 at j = 1943: u = 419 + 1943*512 = 995235, B = 573255442, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 573255442 = 1 ∧ iter 107 5159298977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573255442 ↔ P 5159298977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 13618982. -/
theorem cell8_meet : iter 26 573255442 = iter 26 5159298977 := by
  decide +kernel
/-- Cell 9 at j = 1943: u = 675 + 1943*1024 = 1990307, B = 1146416914, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 1146416914 = 1 ∧ iter 116 10317752225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1146416914 ↔ P 10317752225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 151481. -/
theorem cell9_meet : iter 43 1146416914 = iter 43 10317752225 := by
  decide +kernel
/-- Cell 10 at j = 1943: u = 163 + 1943*2048 = 3979427, B = 2292150034, arrivals 109/147. -/
theorem cell10_arrivals :
    iter 109 2292150034 = 1 ∧ iter 147 20629350305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2292150034 ↔ P 20629350305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2292150034 = iter 146 20629350305 := by
  decide +kernel
/-- Cell 11 at j = 1943: u = 1187 + 1943*4096 = 7959715, B = 4584795922, arrivals 137/121. -/
theorem cell11_arrivals :
    iter 137 4584795922 = 1 ∧ iter 121 41263163297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4584795922 ↔ P 41263163297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 136, value 2. -/
theorem cell11_meet : iter 136 4584795922 = iter 136 41263163297 := by
  decide +kernel
/-- Cell 12 at j = 1943: u = 7331 + 1943*8192 = 15924387, B = 9172446994, arrivals 171/206. -/
theorem cell12_arrivals :
    iter 171 9172446994 = 1 ∧ iter 206 82552022945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9172446994 ↔ P 82552022945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9172446994 ≠ iter k 82552022945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1943: u = 3235 + 1943*16384 = 31837347, B = 18338311954, arrivals 196/188. -/
theorem cell13_arrivals :
    iter 196 18338311954 = 1 ∧ iter 188 165044807585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18338311954 ↔ P 165044807585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 18338311954 = iter 195 165044807585 := by
  decide +kernel
/-- Cell 14 at j = 1943: u = 11427 + 1943*32768 = 63679651, B = 36679479058, arrivals 151/140. -/
theorem cell14_arrivals :
    iter 151 36679479058 = 1 ∧ iter 140 330115311521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36679479058 ↔ P 330115311521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36679479058 ≠ iter k 330115311521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1943: u = 27811 + 1943*131072 = 254700707, B = 146707607314, arrivals 180/180. -/
theorem cell16_arrivals :
    iter 180 146707607314 = 1 ∧ iter 180 1320368465825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146707607314 ↔ P 1320368465825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 116310230. -/
theorem cell16_meet : iter 42 146707607314 = iter 42 1320368465825 := by
  decide +kernel
/-- Cell 17 at j = 1943: u = 224419 + 1943*262144 = 509570211, B = 293512441618, arrivals 127/154. -/
theorem cell17_arrivals :
    iter 127 293512441618 = 1 ∧ iter 154 2641611974561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293512441618 ↔ P 2641611974561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 293512441618 ≠ iter k 2641611974561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1943: u = 93347 + 1943*524288 = 1018784931, B = 586820120338, arrivals 155/201. -/
theorem cell18_arrivals :
    iter 155 586820120338 = 1 ∧ iter 201 5281381083041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586820120338 ↔ P 5281381083041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 586820120338 = iter 200 5281381083041 := by
  decide +kernel
/-- Cell 28 at j = 1943: u = 409824419 + 1943*452984832 = 880559352995, B = 507202187325202, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 507202187325202 = 1 ∧ iter 179 4564819685926817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507202187325202 ↔ P 4564819685926817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 655958. -/
theorem cell28_meet : iter 85 507202187325202 = iter 85 4564819685926817 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1943: [0, 4, 6, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2238418 ≠ iter k 20145761 ∧
    iter k 35824402 ≠ iter k 322419617 ∧
    iter k 143310610 ≠ iter k 1289795489 ∧
    iter k 9172446994 ≠ iter k 82552022945 ∧
    iter k 36679479058 ≠ iter k 330115311521 ∧
    iter k 293512441618 ≠ iter k 2641611974561 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1943

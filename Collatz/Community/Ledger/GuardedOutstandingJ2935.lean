set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2935.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2935, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2935 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2935.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2935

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










/-- Cell 0 at j = 2935: u = 0 + 2935*2 = 5870, B = 3381202, arrivals 74/74. -/
theorem cell0_arrivals :
    iter 74 3381202 = 1 ∧ iter 74 30430817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3381202 ↔ P 30430817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 63, value 227. -/
theorem cell0_meet : iter 63 3381202 = iter 63 30430817 := by
  decide +kernel
/-- Cell 1 at j = 2935: u = 1 + 2935*4 = 11741, B = 6762898, arrivals 80/191. -/
theorem cell1_arrivals :
    iter 80 6762898 = 1 ∧ iter 191 60866081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6762898 ↔ P 60866081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6762898 ≠ iter k 60866081 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2935: u = 7 + 2935*8 = 23487, B = 13528594, arrivals 173/165. -/
theorem cell2_arrivals :
    iter 173 13528594 = 1 ∧ iter 165 121757345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13528594 ↔ P 121757345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 13528594 = iter 172 121757345 := by
  decide +kernel
/-- Cell 3 at j = 2935: u = 11 + 2935*16 = 46971, B = 27055378, arrivals 109/177. -/
theorem cell3_arrivals :
    iter 109 27055378 = 1 ∧ iter 177 243498401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27055378 ↔ P 243498401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 176, value 2. -/
theorem cell3_meet : iter 176 27055378 = iter 176 243498401 := by
  decide +kernel
/-- Cell 4 at j = 2935: u = 19 + 2935*32 = 93939, B = 54108946, arrivals 83/83. -/
theorem cell4_arrivals :
    iter 83 54108946 = 1 ∧ iter 83 486980513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54108946 ↔ P 486980513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 3818. -/
theorem cell4_meet : iter 55 54108946 = iter 55 486980513 := by
  decide +kernel
/-- Cell 5 at j = 2935: u = 3 + 2935*64 = 187843, B = 108197650, arrivals 168/111. -/
theorem cell5_arrivals :
    iter 168 108197650 = 1 ∧ iter 111 973778849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108197650 ↔ P 973778849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108197650 ≠ iter k 973778849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2935: u = 99 + 2935*128 = 375779, B = 216448786, arrivals 177/112. -/
theorem cell6_arrivals :
    iter 177 216448786 = 1 ∧ iter 112 1948039073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216448786 ↔ P 1948039073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 216448786 ≠ iter k 1948039073 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2935: u = 35 + 2935*256 = 751395, B = 432803602, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 432803602 = 1 ∧ iter 151 3895232417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432803602 ↔ P 3895232417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 32940290. -/
theorem cell7_meet : iter 37 432803602 = iter 37 3895232417 := by
  decide +kernel
/-- Cell 8 at j = 2935: u = 419 + 2935*512 = 1503139, B = 865808146, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 865808146 = 1 ∧ iter 179 7792273313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865808146 ↔ P 7792273313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 18283763. -/
theorem cell8_meet : iter 23 865808146 = iter 23 7792273313 := by
  decide +kernel
/-- Cell 9 at j = 2935: u = 675 + 2935*1024 = 3006115, B = 1731522322, arrivals 115/237. -/
theorem cell9_arrivals :
    iter 115 1731522322 = 1 ∧ iter 237 15583700897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1731522322 ↔ P 15583700897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 236, value 2. -/
theorem cell9_meet : iter 236 1731522322 = iter 236 15583700897 := by
  decide +kernel
/-- Cell 10 at j = 2935: u = 163 + 2935*2048 = 6011043, B = 3462360850, arrivals 84/84. -/
theorem cell10_arrivals :
    iter 84 3462360850 = 1 ∧ iter 84 31161247649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3462360850 ↔ P 31161247649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 39, value 2439974. -/
theorem cell10_meet : iter 39 3462360850 = iter 39 31161247649 := by
  decide +kernel
/-- Cell 11 at j = 2935: u = 1187 + 2935*4096 = 12022947, B = 6925217554, arrivals 193/147. -/
theorem cell11_arrivals :
    iter 193 6925217554 = 1 ∧ iter 147 62326957985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6925217554 ↔ P 62326957985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 6925217554 = iter 192 62326957985 := by
  decide +kernel
/-- Cell 12 at j = 2935: u = 7331 + 2935*8192 = 24050851, B = 13853290258, arrivals 156/194. -/
theorem cell12_arrivals :
    iter 156 13853290258 = 1 ∧ iter 194 124679612321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13853290258 ↔ P 124679612321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 13853290258 = iter 193 124679612321 := by
  decide +kernel
/-- Cell 13 at j = 2935: u = 3235 + 2935*16384 = 48090275, B = 27699998482, arrivals 184/157. -/
theorem cell13_arrivals :
    iter 184 27699998482 = 1 ∧ iter 157 249299986337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27699998482 ↔ P 249299986337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27699998482 ≠ iter k 249299986337 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2935: u = 11427 + 2935*32768 = 96185507, B = 55402852114, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 55402852114 = 1 ∧ iter 158 498625669025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55402852114 ↔ P 498625669025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 85, value 12692882. -/
theorem cell14_meet : iter 85 55402852114 = iter 85 498625669025 := by
  decide +kernel
/-- Cell 16 at j = 2935: u = 27811 + 2935*131072 = 384724131, B = 221601099538, arrivals 187/198. -/
theorem cell16_arrivals :
    iter 187 221601099538 = 1 ∧ iter 198 1994409895841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221601099538 ↔ P 1994409895841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 221601099538 ≠ iter k 1994409895841 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2935: u = 224419 + 2935*262144 = 769617059, B = 443299426066, arrivals 188/207. -/
theorem cell17_arrivals :
    iter 188 443299426066 = 1 ∧ iter 207 3989694834593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443299426066 ↔ P 3989694834593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 443299426066 ≠ iter k 3989694834593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2935: u = 93347 + 2935*524288 = 1538878627, B = 886394089234, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 886394089234 = 1 ∧ iter 200 7977546803105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886394089234 ↔ P 7977546803105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 20. -/
theorem cell18_meet : iter 194 886394089234 = iter 194 7977546803105 := by
  decide +kernel
/-- Cell 28 at j = 2935: u = 409824419 + 2935*452984832 = 1329920306339, B = 766034096451346, arrivals 197/270. -/
theorem cell28_arrivals :
    iter 197 766034096451346 = 1 ∧ iter 270 6894306868062113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766034096451346 ↔ P 6894306868062113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 766034096451346 ≠ iter k 6894306868062113 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2935: [1, 5, 6, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6762898 ≠ iter k 60866081 ∧
    iter k 108197650 ≠ iter k 973778849 ∧
    iter k 216448786 ≠ iter k 1948039073 ∧
    iter k 27699998482 ≠ iter k 249299986337 ∧
    iter k 221601099538 ≠ iter k 1994409895841 ∧
    iter k 443299426066 ≠ iter k 3989694834593 ∧
    iter k 766034096451346 ≠ iter k 6894306868062113 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2935

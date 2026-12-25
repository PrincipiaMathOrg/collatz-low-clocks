set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1104.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1104, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1104 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1104.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1104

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










/-- Cell 0 at j = 1104: u = 0 + 1104*2 = 2208, B = 1271890, arrivals 114/95. -/
theorem cell0_arrivals :
    iter 114 1271890 = 1 ∧ iter 95 11447009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1271890 ↔ P 11447009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1271890 ≠ iter k 11447009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1104: u = 1 + 1104*4 = 4417, B = 2544274, arrivals 104/115. -/
theorem cell1_arrivals :
    iter 104 2544274 = 1 ∧ iter 115 22898465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2544274 ↔ P 22898465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2544274 ≠ iter k 22898465 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1104: u = 7 + 1104*8 = 8839, B = 5091346, arrivals 105/162. -/
theorem cell2_arrivals :
    iter 105 5091346 = 1 ∧ iter 162 45822113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5091346 ↔ P 45822113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5091346 ≠ iter k 45822113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1104: u = 11 + 1104*16 = 17675, B = 10180882, arrivals 163/144. -/
theorem cell3_arrivals :
    iter 163 10180882 = 1 ∧ iter 144 91627937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10180882 ↔ P 91627937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10180882 ≠ iter k 91627937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1104: u = 19 + 1104*32 = 35347, B = 20359954, arrivals 110/91. -/
theorem cell4_arrivals :
    iter 110 20359954 = 1 ∧ iter 91 183239585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20359954 ↔ P 183239585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20359954 ≠ iter k 183239585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1104: u = 3 + 1104*64 = 70659, B = 40699666, arrivals 108/92. -/
theorem cell5_arrivals :
    iter 108 40699666 = 1 ∧ iter 92 366296993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40699666 ↔ P 366296993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2. -/
theorem cell5_meet : iter 107 40699666 = iter 107 366296993 := by
  decide +kernel
/-- Cell 6 at j = 1104: u = 99 + 1104*128 = 141411, B = 81452818, arrivals 166/101. -/
theorem cell6_arrivals :
    iter 166 81452818 = 1 ∧ iter 101 733075361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81452818 ↔ P 733075361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 81452818 ≠ iter k 733075361 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1104: u = 35 + 1104*256 = 282659, B = 162811666, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 162811666 = 1 ∧ iter 167 1465304993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162811666 ↔ P 1465304993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16299551. -/
theorem cell7_meet : iter 16 162811666 = iter 16 1465304993 := by
  decide +kernel
/-- Cell 8 at j = 1104: u = 419 + 1104*512 = 565667, B = 325824274, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 325824274 = 1 ∧ iter 114 2932418465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325824274 ↔ P 2932418465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 24464414. -/
theorem cell8_meet : iter 18 325824274 = iter 18 2932418465 := by
  decide +kernel
/-- Cell 9 at j = 1104: u = 675 + 1104*1024 = 1131171, B = 651554578, arrivals 150/169. -/
theorem cell9_arrivals :
    iter 150 651554578 = 1 ∧ iter 169 5863991201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651554578 ↔ P 5863991201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 651554578 ≠ iter k 5863991201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1104: u = 163 + 1104*2048 = 2261155, B = 1302425362, arrivals 97/208. -/
theorem cell10_arrivals :
    iter 97 1302425362 = 1 ∧ iter 208 11721828257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1302425362 ↔ P 11721828257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1302425362 ≠ iter k 11721828257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1104: u = 1187 + 1104*4096 = 4523171, B = 2605346578, arrivals 114/155. -/
theorem cell11_arrivals :
    iter 114 2605346578 = 1 ∧ iter 155 23448119201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2605346578 ↔ P 23448119201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2605346578 ≠ iter k 23448119201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1104: u = 7331 + 1104*8192 = 9051299, B = 5213548306, arrivals 99/115. -/
theorem cell12_arrivals :
    iter 99 5213548306 = 1 ∧ iter 115 46921934753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5213548306 ↔ P 46921934753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 114, value 2. -/
theorem cell12_meet : iter 114 5213548306 = iter 114 46921934753 := by
  decide +kernel
/-- Cell 13 at j = 1104: u = 3235 + 1104*16384 = 18091171, B = 10420514578, arrivals 230/154. -/
theorem cell13_arrivals :
    iter 230 10420514578 = 1 ∧ iter 154 93784631201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10420514578 ↔ P 93784631201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 10420514578 = iter 229 93784631201 := by
  decide +kernel
/-- Cell 14 at j = 1104: u = 11427 + 1104*32768 = 36187299, B = 20843884306, arrivals 117/117. -/
theorem cell14_arrivals :
    iter 117 20843884306 = 1 ∧ iter 117 187594958753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20843884306 ↔ P 187594958753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 2614322. -/
theorem cell14_meet : iter 51 20843884306 = iter 51 187594958753 := by
  decide +kernel
/-- Cell 16 at j = 1104: u = 27811 + 1104*131072 = 144731299, B = 83365228306, arrivals 176/168. -/
theorem cell16_arrivals :
    iter 176 83365228306 = 1 ∧ iter 168 750287054753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83365228306 ↔ P 750287054753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 83365228306 = iter 175 750287054753 := by
  decide +kernel
/-- Cell 17 at j = 1104: u = 224419 + 1104*262144 = 289631395, B = 166827683602, arrivals 177/177. -/
theorem cell17_arrivals :
    iter 177 166827683602 = 1 ∧ iter 177 1501449152417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166827683602 ↔ P 1501449152417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 68, value 28279550. -/
theorem cell17_meet : iter 68 166827683602 = iter 68 1501449152417 := by
  decide +kernel
/-- Cell 18 at j = 1104: u = 93347 + 1104*524288 = 578907299, B = 333450604306, arrivals 178/170. -/
theorem cell18_arrivals :
    iter 178 333450604306 = 1 ∧ iter 170 3001055438753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333450604306 ↔ P 3001055438753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 333450604306 = iter 177 3001055438753 := by
  decide +kernel
/-- Cell 28 at j = 1104: u = 409824419 + 1104*452984832 = 500505078947, B = 288290925473554, arrivals 267/191. -/
theorem cell28_arrivals :
    iter 267 288290925473554 = 1 ∧ iter 191 2594618329261985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288290925473554 ↔ P 2594618329261985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 2. -/
theorem cell28_meet : iter 266 288290925473554 = iter 266 2594618329261985 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1104: [0, 1, 2, 3, 4, 6, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1271890 ≠ iter k 11447009 ∧
    iter k 2544274 ≠ iter k 22898465 ∧
    iter k 5091346 ≠ iter k 45822113 ∧
    iter k 10180882 ≠ iter k 91627937 ∧
    iter k 20359954 ≠ iter k 183239585 ∧
    iter k 81452818 ≠ iter k 733075361 ∧
    iter k 651554578 ≠ iter k 5863991201 ∧
    iter k 1302425362 ≠ iter k 11721828257 ∧
    iter k 2605346578 ≠ iter k 23448119201 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1104

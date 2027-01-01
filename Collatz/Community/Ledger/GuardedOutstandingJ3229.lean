set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3229.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3229, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3229 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3229.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3229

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










/-- Cell 0 at j = 3229: u = 0 + 3229*2 = 6458, B = 3719890, arrivals 76/95. -/
theorem cell0_arrivals :
    iter 76 3719890 = 1 ∧ iter 95 33479009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3719890 ↔ P 33479009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3719890 ≠ iter k 33479009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3229: u = 1 + 3229*4 = 12917, B = 7440274, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 7440274 = 1 ∧ iter 77 66962465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7440274 ↔ P 66962465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 176762. -/
theorem cell1_meet : iter 26 7440274 = iter 26 66962465 := by
  decide +kernel
/-- Cell 2 at j = 3229: u = 7 + 3229*8 = 25839, B = 14883346, arrivals 100/100. -/
theorem cell2_arrivals :
    iter 100 14883346 = 1 ∧ iter 100 133950113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14883346 ↔ P 133950113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 27, value 1591145. -/
theorem cell2_meet : iter 27 14883346 = iter 27 133950113 := by
  decide +kernel
/-- Cell 3 at j = 3229: u = 11 + 3229*16 = 51675, B = 29764882, arrivals 163/163. -/
theorem cell3_arrivals :
    iter 163 29764882 = 1 ∧ iter 163 267883937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29764882 ↔ P 267883937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 136, value 209. -/
theorem cell3_meet : iter 136 29764882 = iter 136 267883937 := by
  decide +kernel
/-- Cell 4 at j = 3229: u = 19 + 3229*32 = 103347, B = 59527954, arrivals 164/137. -/
theorem cell4_arrivals :
    iter 164 59527954 = 1 ∧ iter 137 535751585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59527954 ↔ P 535751585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59527954 ≠ iter k 535751585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3229: u = 3 + 3229*64 = 206659, B = 119035666, arrivals 222/130. -/
theorem cell5_arrivals :
    iter 222 119035666 = 1 ∧ iter 130 1071320993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119035666 ↔ P 1071320993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 221, value 2. -/
theorem cell5_meet : iter 221 119035666 = iter 221 1071320993 := by
  decide +kernel
/-- Cell 6 at j = 3229: u = 99 + 3229*128 = 413411, B = 238124818, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 238124818 = 1 ∧ iter 139 2143123361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238124818 ↔ P 2143123361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 25457375. -/
theorem cell6_meet : iter 27 238124818 = iter 27 2143123361 := by
  decide +kernel
/-- Cell 7 at j = 3229: u = 35 + 3229*256 = 826659, B = 476155666, arrivals 205/121. -/
theorem cell7_arrivals :
    iter 205 476155666 = 1 ∧ iter 121 4285400993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476155666 ↔ P 4285400993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 204, value 2. -/
theorem cell7_meet : iter 204 476155666 = iter 204 4285400993 := by
  decide +kernel
/-- Cell 8 at j = 3229: u = 419 + 3229*512 = 1653667, B = 952512274, arrivals 141/179. -/
theorem cell8_arrivals :
    iter 141 952512274 = 1 ∧ iter 179 8572610465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952512274 ↔ P 8572610465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 178, value 2. -/
theorem cell8_meet : iter 178 952512274 = iter 178 8572610465 := by
  decide +kernel
/-- Cell 9 at j = 3229: u = 675 + 3229*1024 = 3307171, B = 1904930578, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1904930578 = 1 ∧ iter 115 17144375201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1904930578 ↔ P 17144375201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 16970978. -/
theorem cell9_meet : iter 29 1904930578 = iter 29 17144375201 := by
  decide +kernel
/-- Cell 10 at j = 3229: u = 163 + 3229*2048 = 6613155, B = 3809177362, arrivals 108/108. -/
theorem cell10_arrivals :
    iter 108 3809177362 = 1 ∧ iter 108 34282596257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3809177362 ↔ P 34282596257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 46, value 566237. -/
theorem cell10_meet : iter 46 3809177362 = iter 46 34282596257 := by
  decide +kernel
/-- Cell 11 at j = 3229: u = 1187 + 3229*4096 = 13227171, B = 7618850578, arrivals 120/209. -/
theorem cell11_arrivals :
    iter 120 7618850578 = 1 ∧ iter 209 68569655201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7618850578 ↔ P 68569655201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7618850578 ≠ iter k 68569655201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3229: u = 7331 + 3229*8192 = 26459299, B = 15240556306, arrivals 110/172. -/
theorem cell12_arrivals :
    iter 110 15240556306 = 1 ∧ iter 172 137165006753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15240556306 ↔ P 137165006753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 15240556306 = iter 171 137165006753 := by
  decide +kernel
/-- Cell 13 at j = 3229: u = 3235 + 3229*16384 = 52907171, B = 30474530578, arrivals 230/230. -/
theorem cell13_arrivals :
    iter 230 30474530578 = 1 ∧ iter 230 274270775201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30474530578 ↔ P 274270775201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 9060113. -/
theorem cell13_meet : iter 45 30474530578 = iter 45 274270775201 := by
  decide +kernel
/-- Cell 14 at j = 3229: u = 11427 + 3229*32768 = 105819299, B = 60951916306, arrivals 123/109. -/
theorem cell14_arrivals :
    iter 123 60951916306 = 1 ∧ iter 109 548567246753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60951916306 ↔ P 548567246753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 2. -/
theorem cell14_meet : iter 122 60951916306 = iter 122 548567246753 := by
  decide +kernel
/-- Cell 16 at j = 3229: u = 27811 + 3229*131072 = 423259299, B = 243797356306, arrivals 111/187. -/
theorem cell16_arrivals :
    iter 111 243797356306 = 1 ∧ iter 187 2194176206753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243797356306 ↔ P 2194176206753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 186, value 2. -/
theorem cell16_meet : iter 186 243797356306 = iter 186 2194176206753 := by
  decide +kernel
/-- Cell 17 at j = 3229: u = 224419 + 3229*262144 = 846687395, B = 487691939602, arrivals 150/177. -/
theorem cell17_arrivals :
    iter 150 487691939602 = 1 ∧ iter 177 4389227456417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487691939602 ↔ P 4389227456417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 487691939602 ≠ iter k 4389227456417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3229: u = 93347 + 3229*524288 = 1693019299, B = 975179116306, arrivals 170/189. -/
theorem cell18_arrivals :
    iter 170 975179116306 = 1 ∧ iter 189 8776612046753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975179116306 ↔ P 8776612046753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 975179116306 ≠ iter k 8776612046753 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3229: u = 409824419 + 3229*452984832 = 1463097846947, B = 842744359841554, arrivals 267/194. -/
theorem cell28_arrivals :
    iter 267 842744359841554 = 1 ∧ iter 194 7584699238573985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842744359841554 ↔ P 7584699238573985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 842744359841554 ≠ iter k 7584699238573985 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3229: [0, 4, 11, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3719890 ≠ iter k 33479009 ∧
    iter k 59527954 ≠ iter k 535751585 ∧
    iter k 7618850578 ≠ iter k 68569655201 ∧
    iter k 487691939602 ≠ iter k 4389227456417 ∧
    iter k 975179116306 ≠ iter k 8776612046753 ∧
    iter k 842744359841554 ≠ iter k 7584699238573985 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3229

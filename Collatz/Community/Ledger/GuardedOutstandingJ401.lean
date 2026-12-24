set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 401.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 401, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 401 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 401.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ401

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










/-- Cell 0 at j = 401: u = 0 + 401*2 = 802, B = 462034, arrivals 54/122. -/
theorem cell0_arrivals :
    iter 54 462034 = 1 ∧ iter 122 4158305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462034 ↔ P 4158305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 462034 = iter 121 4158305 := by
  decide +kernel
/-- Cell 1 at j = 401: u = 1 + 401*4 = 1605, B = 924562, arrivals 74/66. -/
theorem cell1_arrivals :
    iter 74 924562 = 1 ∧ iter 66 8321057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924562 ↔ P 8321057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 2. -/
theorem cell1_meet : iter 73 924562 = iter 73 8321057 := by
  decide +kernel
/-- Cell 2 at j = 401: u = 7 + 401*8 = 3215, B = 1851922, arrivals 59/75. -/
theorem cell2_arrivals :
    iter 59 1851922 = 1 ∧ iter 75 16667297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1851922 ↔ P 16667297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 74, value 2. -/
theorem cell2_meet : iter 74 1851922 = iter 74 16667297 := by
  decide +kernel
/-- Cell 3 at j = 401: u = 11 + 401*16 = 6427, B = 3702034, arrivals 95/152. -/
theorem cell3_arrivals :
    iter 95 3702034 = 1 ∧ iter 152 33318305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3702034 ↔ P 33318305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3702034 ≠ iter k 33318305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 401: u = 19 + 401*32 = 12851, B = 7402258, arrivals 142/77. -/
theorem cell4_arrivals :
    iter 142 7402258 = 1 ∧ iter 77 66620321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7402258 ↔ P 66620321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7402258 ≠ iter k 66620321 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 401: u = 3 + 401*64 = 25667, B = 14784274, arrivals 127/108. -/
theorem cell5_arrivals :
    iter 127 14784274 = 1 ∧ iter 108 133058465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14784274 ↔ P 133058465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 14784274 ≠ iter k 133058465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 401: u = 99 + 401*128 = 51427, B = 29622034, arrivals 79/79. -/
theorem cell6_arrivals :
    iter 79 29622034 = 1 ∧ iter 79 266598305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29622034 ↔ P 266598305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 2502182. -/
theorem cell6_meet : iter 21 29622034 = iter 21 266598305 := by
  decide +kernel
/-- Cell 7 at j = 401: u = 35 + 401*256 = 102691, B = 59150098, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 59150098 = 1 ∧ iter 137 532350881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59150098 ↔ P 532350881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 8882534. -/
theorem cell7_meet : iter 17 59150098 = iter 17 532350881 := by
  decide +kernel
/-- Cell 8 at j = 401: u = 419 + 401*512 = 205731, B = 118501138, arrivals 203/130. -/
theorem cell8_arrivals :
    iter 203 118501138 = 1 ∧ iter 130 1066510241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118501138 ↔ P 1066510241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 118501138 ≠ iter k 1066510241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 401: u = 675 + 401*1024 = 411299, B = 236908306, arrivals 147/139. -/
theorem cell9_arrivals :
    iter 147 236908306 = 1 ∧ iter 139 2132174753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236908306 ↔ P 2132174753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 146, value 2. -/
theorem cell9_meet : iter 146 236908306 = iter 146 2132174753 := by
  decide +kernel
/-- Cell 10 at j = 401: u = 163 + 401*2048 = 821411, B = 473132818, arrivals 121/116. -/
theorem cell10_arrivals :
    iter 121 473132818 = 1 ∧ iter 116 4258195361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473132818 ↔ P 4258195361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 473132818 ≠ iter k 4258195361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 401: u = 1187 + 401*4096 = 1643683, B = 946761490, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 946761490 = 1 ∧ iter 103 8520853409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946761490 ↔ P 8520853409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 85401074. -/
theorem cell11_meet : iter 32 946761490 = iter 32 8520853409 := by
  decide +kernel
/-- Cell 12 at j = 401: u = 7331 + 401*8192 = 3292323, B = 1896378130, arrivals 115/207. -/
theorem cell12_arrivals :
    iter 115 1896378130 = 1 ∧ iter 207 17067403169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1896378130 ↔ P 17067403169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 1896378130 = iter 206 17067403169 := by
  decide +kernel
/-- Cell 13 at j = 401: u = 3235 + 401*16384 = 6573219, B = 3786174226, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 3786174226 = 1 ∧ iter 154 34075568033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3786174226 ↔ P 34075568033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 73, value 4873727. -/
theorem cell13_meet : iter 73 3786174226 = iter 73 34075568033 := by
  decide +kernel
/-- Cell 14 at j = 401: u = 11427 + 401*32768 = 13151395, B = 7575203602, arrivals 79/109. -/
theorem cell14_arrivals :
    iter 79 7575203602 = 1 ∧ iter 109 68176832417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7575203602 ↔ P 68176832417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 108, value 2. -/
theorem cell14_meet : iter 108 7575203602 = iter 108 68176832417 := by
  decide +kernel
/-- Cell 16 at j = 401: u = 27811 + 401*131072 = 52587683, B = 30290505490, arrivals 108/146. -/
theorem cell16_arrivals :
    iter 108 30290505490 = 1 ∧ iter 146 272614549409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30290505490 ↔ P 272614549409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 30290505490 = iter 145 272614549409 := by
  decide +kernel
/-- Cell 17 at j = 401: u = 224419 + 401*262144 = 105344163, B = 60678237970, arrivals 139/139. -/
theorem cell17_arrivals :
    iter 139 60678237970 = 1 ∧ iter 139 546104141729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60678237970 ↔ P 546104141729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 80, value 7535. -/
theorem cell17_meet : iter 80 60678237970 = iter 80 546104141729 := by
  decide +kernel
/-- Cell 18 at j = 401: u = 93347 + 401*524288 = 210332835, B = 121151713042, arrivals 140/213. -/
theorem cell18_arrivals :
    iter 140 121151713042 = 1 ∧ iter 213 1090365417377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121151713042 ↔ P 1090365417377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 121151713042 ≠ iter k 1090365417377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 401: u = 409824419 + 401*452984832 = 182056742051, B = 104864683421458, arrivals 302/302. -/
theorem cell28_arrivals :
    iter 302 104864683421458 = 1 ∧ iter 302 943782150793121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104864683421458 ↔ P 943782150793121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 473491389044. -/
theorem cell28_meet : iter 49 104864683421458 = iter 49 943782150793121 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 401: [3, 4, 5, 8, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3702034 ≠ iter k 33318305 ∧
    iter k 7402258 ≠ iter k 66620321 ∧
    iter k 14784274 ≠ iter k 133058465 ∧
    iter k 118501138 ≠ iter k 1066510241 ∧
    iter k 473132818 ≠ iter k 4258195361 ∧
    iter k 121151713042 ≠ iter k 1090365417377 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ401

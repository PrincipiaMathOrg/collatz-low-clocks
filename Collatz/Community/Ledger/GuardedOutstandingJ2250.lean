set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2250.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2250, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2250 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2250.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2250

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










/-- Cell 0 at j = 2250: u = 0 + 2250*2 = 4500, B = 2592082, arrivals 142/161. -/
theorem cell0_arrivals :
    iter 142 2592082 = 1 ∧ iter 161 23328737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2592082 ↔ P 23328737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2592082 ≠ iter k 23328737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2250: u = 1 + 2250*4 = 9001, B = 5184658, arrivals 124/143. -/
theorem cell1_arrivals :
    iter 124 5184658 = 1 ∧ iter 143 46661921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5184658 ↔ P 46661921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5184658 ≠ iter k 46661921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2250: u = 7 + 2250*8 = 18007, B = 10372114, arrivals 98/120. -/
theorem cell2_arrivals :
    iter 98 10372114 = 1 ∧ iter 120 93349025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10372114 ↔ P 93349025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 10372114 = iter 119 93349025 := by
  decide +kernel
/-- Cell 3 at j = 2250: u = 11 + 2250*16 = 36011, B = 20742418, arrivals 156/183. -/
theorem cell3_arrivals :
    iter 156 20742418 = 1 ∧ iter 183 186681761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20742418 ↔ P 186681761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20742418 ≠ iter k 186681761 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2250: u = 19 + 2250*32 = 72019, B = 41483026, arrivals 70/211. -/
theorem cell4_arrivals :
    iter 70 41483026 = 1 ∧ iter 211 373347233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41483026 ↔ P 373347233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41483026 ≠ iter k 373347233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2250: u = 3 + 2250*64 = 144003, B = 82945810, arrivals 128/166. -/
theorem cell5_arrivals :
    iter 128 82945810 = 1 ∧ iter 166 746512289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82945810 ↔ P 746512289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 82945810 = iter 165 746512289 := by
  decide +kernel
/-- Cell 6 at j = 2250: u = 99 + 2250*128 = 288099, B = 165945106, arrivals 75/167. -/
theorem cell6_arrivals :
    iter 75 165945106 = 1 ∧ iter 167 1493505953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165945106 ↔ P 1493505953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 166, value 2. -/
theorem cell6_meet : iter 166 165945106 = iter 166 1493505953 := by
  decide +kernel
/-- Cell 7 at j = 2250: u = 35 + 2250*256 = 576035, B = 331796242, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 331796242 = 1 ∧ iter 168 2986166177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331796242 ↔ P 2986166177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 5255048. -/
theorem cell7_meet : iter 25 331796242 = iter 25 2986166177 := by
  decide +kernel
/-- Cell 8 at j = 2250: u = 419 + 2250*512 = 1152419, B = 663793426, arrivals 126/77. -/
theorem cell8_arrivals :
    iter 126 663793426 = 1 ∧ iter 77 5974140833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663793426 ↔ P 5974140833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 663793426 ≠ iter k 5974140833 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2250: u = 675 + 2250*1024 = 2304675, B = 1327492882, arrivals 262/159. -/
theorem cell9_arrivals :
    iter 262 1327492882 = 1 ∧ iter 159 11947435937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1327492882 ↔ P 11947435937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1327492882 ≠ iter k 11947435937 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2250: u = 163 + 2250*2048 = 4608163, B = 2654301970, arrivals 152/244. -/
theorem cell10_arrivals :
    iter 152 2654301970 = 1 ∧ iter 244 23888717729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2654301970 ↔ P 23888717729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 243, value 2. -/
theorem cell10_meet : iter 243 2654301970 = iter 243 23888717729 := by
  decide +kernel
/-- Cell 11 at j = 2250: u = 1187 + 2250*4096 = 9217187, B = 5309099794, arrivals 264/129. -/
theorem cell11_arrivals :
    iter 264 5309099794 = 1 ∧ iter 129 47781898145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5309099794 ↔ P 47781898145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5309099794 ≠ iter k 47781898145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2250: u = 7331 + 2250*8192 = 18439331, B = 10621054738, arrivals 81/130. -/
theorem cell12_arrivals :
    iter 81 10621054738 = 1 ∧ iter 130 95589492641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10621054738 ↔ P 95589492641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10621054738 ≠ iter k 95589492641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2250: u = 3235 + 2250*16384 = 36867235, B = 21235527442, arrivals 109/215. -/
theorem cell13_arrivals :
    iter 109 21235527442 = 1 ∧ iter 215 191119746977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21235527442 ↔ P 191119746977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 214, value 2. -/
theorem cell13_meet : iter 214 21235527442 = iter 214 191119746977 := by
  decide +kernel
/-- Cell 14 at j = 2250: u = 11427 + 2250*32768 = 73739427, B = 42473910034, arrivals 205/202. -/
theorem cell14_arrivals :
    iter 205 42473910034 = 1 ∧ iter 202 382265190305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42473910034 ↔ P 382265190305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42473910034 ≠ iter k 382265190305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2250: u = 27811 + 2250*131072 = 294939811, B = 169885331218, arrivals 177/215. -/
theorem cell16_arrivals :
    iter 177 169885331218 = 1 ∧ iter 215 1528967980961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169885331218 ↔ P 1528967980961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 214, value 2. -/
theorem cell16_meet : iter 214 169885331218 = iter 214 1528967980961 := by
  decide +kernel
/-- Cell 17 at j = 2250: u = 224419 + 2250*262144 = 590048419, B = 339867889426, arrivals 135/235. -/
theorem cell17_arrivals :
    iter 135 339867889426 = 1 ∧ iter 235 3058811004833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339867889426 ↔ P 3058811004833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 234, value 2. -/
theorem cell17_meet : iter 234 339867889426 = iter 234 3058811004833 := by
  decide +kernel
/-- Cell 18 at j = 2250: u = 93347 + 2250*524288 = 1179741347, B = 679531015954, arrivals 179/179. -/
theorem cell18_arrivals :
    iter 179 679531015954 = 1 ∧ iter 179 6115779143585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679531015954 ↔ P 6115779143585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 64, value 22753514. -/
theorem cell18_meet : iter 64 679531015954 = iter 64 6115779143585 := by
  decide +kernel
/-- Cell 28 at j = 2250: u = 409824419 + 2250*452984832 = 1019625696419, B = 587304401137426, arrivals 141/314. -/
theorem cell28_arrivals :
    iter 141 587304401137426 = 1 ∧ iter 314 5285739610236833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587304401137426 ↔ P 5285739610236833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 587304401137426 ≠ iter k 5285739610236833 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2250: [0, 1, 3, 4, 8, 9, 11, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2592082 ≠ iter k 23328737 ∧
    iter k 5184658 ≠ iter k 46661921 ∧
    iter k 20742418 ≠ iter k 186681761 ∧
    iter k 41483026 ≠ iter k 373347233 ∧
    iter k 663793426 ≠ iter k 5974140833 ∧
    iter k 1327492882 ≠ iter k 11947435937 ∧
    iter k 5309099794 ≠ iter k 47781898145 ∧
    iter k 10621054738 ≠ iter k 95589492641 ∧
    iter k 42473910034 ≠ iter k 382265190305 ∧
    iter k 587304401137426 ≠ iter k 5285739610236833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2250

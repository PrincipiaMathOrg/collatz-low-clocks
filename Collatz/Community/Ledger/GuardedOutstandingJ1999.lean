set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1999.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1999, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1999 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1999.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1999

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










/-- Cell 0 at j = 1999: u = 0 + 1999*2 = 3998, B = 2302930, arrivals 126/107. -/
theorem cell0_arrivals :
    iter 126 2302930 = 1 ∧ iter 107 20726369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2302930 ↔ P 20726369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2302930 ≠ iter k 20726369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1999: u = 1 + 1999*4 = 7997, B = 4606354, arrivals 127/108. -/
theorem cell1_arrivals :
    iter 127 4606354 = 1 ∧ iter 108 41457185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4606354 ↔ P 41457185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4606354 ≠ iter k 41457185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1999: u = 7 + 1999*8 = 15999, B = 9215506, arrivals 147/166. -/
theorem cell2_arrivals :
    iter 147 9215506 = 1 ∧ iter 166 82939553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9215506 ↔ P 82939553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9215506 ≠ iter k 82939553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1999: u = 11 + 1999*16 = 31995, B = 18429202, arrivals 75/186. -/
theorem cell3_arrivals :
    iter 75 18429202 = 1 ∧ iter 186 165862817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18429202 ↔ P 165862817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18429202 ≠ iter k 165862817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1999: u = 19 + 1999*32 = 63987, B = 36856594, arrivals 149/149. -/
theorem cell4_arrivals :
    iter 149 36856594 = 1 ∧ iter 149 331709345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36856594 ↔ P 331709345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 53, value 31205. -/
theorem cell4_meet : iter 53 36856594 = iter 53 331709345 := by
  decide +kernel
/-- Cell 5 at j = 1999: u = 3 + 1999*64 = 127939, B = 73692946, arrivals 196/226. -/
theorem cell5_arrivals :
    iter 196 73692946 = 1 ∧ iter 226 663236513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73692946 ↔ P 663236513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 225, value 2. -/
theorem cell5_meet : iter 225 73692946 = iter 225 663236513 := by
  decide +kernel
/-- Cell 6 at j = 1999: u = 99 + 1999*128 = 255971, B = 147439378, arrivals 127/75. -/
theorem cell6_arrivals :
    iter 127 147439378 = 1 ∧ iter 75 1326954401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147439378 ↔ P 1326954401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 147439378 = iter 126 1326954401 := by
  decide +kernel
/-- Cell 7 at j = 1999: u = 35 + 1999*256 = 511779, B = 294784786, arrivals 198/198. -/
theorem cell7_arrivals :
    iter 198 294784786 = 1 ∧ iter 198 2653063073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294784786 ↔ P 2653063073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 66401471. -/
theorem cell7_meet : iter 18 294784786 = iter 18 2653063073 := by
  decide +kernel
/-- Cell 8 at j = 1999: u = 419 + 1999*512 = 1023907, B = 589770514, arrivals 172/80. -/
theorem cell8_arrivals :
    iter 172 589770514 = 1 ∧ iter 80 5307934625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589770514 ↔ P 5307934625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 171, value 2. -/
theorem cell8_meet : iter 171 589770514 = iter 171 5307934625 := by
  decide +kernel
/-- Cell 9 at j = 1999: u = 675 + 1999*1024 = 2047651, B = 1179447058, arrivals 181/154. -/
theorem cell9_arrivals :
    iter 181 1179447058 = 1 ∧ iter 154 10615023521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179447058 ↔ P 10615023521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1179447058 ≠ iter k 10615023521 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1999: u = 163 + 1999*2048 = 4094115, B = 2358210322, arrivals 117/231. -/
theorem cell10_arrivals :
    iter 117 2358210322 = 1 ∧ iter 231 21223892897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2358210322 ↔ P 21223892897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 230, value 2. -/
theorem cell10_meet : iter 230 2358210322 = iter 230 21223892897 := by
  decide +kernel
/-- Cell 11 at j = 1999: u = 1187 + 1999*4096 = 8189091, B = 4716916498, arrivals 194/164. -/
theorem cell11_arrivals :
    iter 194 4716916498 = 1 ∧ iter 164 42452248481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4716916498 ↔ P 42452248481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 193, value 2. -/
theorem cell11_meet : iter 193 4716916498 = iter 193 42452248481 := by
  decide +kernel
/-- Cell 12 at j = 1999: u = 7331 + 1999*8192 = 16383139, B = 9436688146, arrivals 157/168. -/
theorem cell12_arrivals :
    iter 157 9436688146 = 1 ∧ iter 168 84930193313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9436688146 ↔ P 84930193313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9436688146 ≠ iter k 84930193313 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1999: u = 3235 + 1999*16384 = 32754851, B = 18866794258, arrivals 196/166. -/
theorem cell13_arrivals :
    iter 196 18866794258 = 1 ∧ iter 166 169801148321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18866794258 ↔ P 169801148321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 18866794258 = iter 195 169801148321 := by
  decide +kernel
/-- Cell 14 at j = 1999: u = 11427 + 1999*32768 = 65514659, B = 37736443666, arrivals 216/121. -/
theorem cell14_arrivals :
    iter 216 37736443666 = 1 ∧ iter 121 339627992993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37736443666 ↔ P 339627992993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37736443666 ≠ iter k 339627992993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1999: u = 27811 + 1999*131072 = 262040739, B = 150935465746, arrivals 137/123. -/
theorem cell16_arrivals :
    iter 137 150935465746 = 1 ∧ iter 123 1358419191713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150935465746 ↔ P 1358419191713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 136, value 2. -/
theorem cell16_meet : iter 136 150935465746 = iter 136 1358419191713 := by
  decide +kernel
/-- Cell 17 at j = 1999: u = 224419 + 1999*262144 = 524250275, B = 301968158482, arrivals 181/200. -/
theorem cell17_arrivals :
    iter 181 301968158482 = 1 ∧ iter 200 2717713426337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301968158482 ↔ P 2717713426337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 301968158482 ≠ iter k 2717713426337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1999: u = 93347 + 1999*524288 = 1048145059, B = 603731554066, arrivals 209/247. -/
theorem cell18_arrivals :
    iter 209 603731554066 = 1 ∧ iter 247 5433583986593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603731554066 ↔ P 5433583986593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 246, value 2. -/
theorem cell18_meet : iter 246 603731554066 = iter 246 5433583986593 := by
  decide +kernel
/-- Cell 28 at j = 1999: u = 409824419 + 1999*452984832 = 905926503587, B = 521813666066194, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 521813666066194 = 1 ∧ iter 195 4696322994595745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521813666066194 ↔ P 4696322994595745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 147, value 2441. -/
theorem cell28_meet : iter 147 521813666066194 = iter 147 4696322994595745 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1999: [0, 1, 2, 3, 9, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2302930 ≠ iter k 20726369 ∧
    iter k 4606354 ≠ iter k 41457185 ∧
    iter k 9215506 ≠ iter k 82939553 ∧
    iter k 18429202 ≠ iter k 165862817 ∧
    iter k 1179447058 ≠ iter k 10615023521 ∧
    iter k 9436688146 ≠ iter k 84930193313 ∧
    iter k 37736443666 ≠ iter k 339627992993 ∧
    iter k 301968158482 ≠ iter k 2717713426337 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1999

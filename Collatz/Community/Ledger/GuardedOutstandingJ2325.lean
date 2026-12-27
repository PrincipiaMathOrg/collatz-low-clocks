set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2325.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2325, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2325 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2325.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2325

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










/-- Cell 0 at j = 2325: u = 0 + 2325*2 = 4650, B = 2678482, arrivals 169/169. -/
theorem cell0_arrivals :
    iter 169 2678482 = 1 ∧ iter 169 24106337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2678482 ↔ P 24106337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 92, value 389. -/
theorem cell0_meet : iter 92 2678482 = iter 92 24106337 := by
  decide +kernel
/-- Cell 1 at j = 2325: u = 1 + 2325*4 = 9301, B = 5357458, arrivals 132/170. -/
theorem cell1_arrivals :
    iter 132 5357458 = 1 ∧ iter 170 48217121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5357458 ↔ P 48217121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 169, value 2. -/
theorem cell1_meet : iter 169 5357458 = iter 169 48217121 := by
  decide +kernel
/-- Cell 2 at j = 2325: u = 7 + 2325*8 = 18607, B = 10717714, arrivals 52/155. -/
theorem cell2_arrivals :
    iter 52 10717714 = 1 ∧ iter 155 96459425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10717714 ↔ P 96459425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10717714 ≠ iter k 96459425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2325: u = 11 + 2325*16 = 37211, B = 21433618, arrivals 99/115. -/
theorem cell3_arrivals :
    iter 99 21433618 = 1 ∧ iter 115 192902561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21433618 ↔ P 192902561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 2. -/
theorem cell3_meet : iter 114 21433618 = iter 114 192902561 := by
  decide +kernel
/-- Cell 4 at j = 2325: u = 19 + 2325*32 = 74419, B = 42865426, arrivals 154/173. -/
theorem cell4_arrivals :
    iter 154 42865426 = 1 ∧ iter 173 385788833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42865426 ↔ P 385788833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42865426 ≠ iter k 385788833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2325: u = 3 + 2325*64 = 148803, B = 85710610, arrivals 117/277. -/
theorem cell5_arrivals :
    iter 117 85710610 = 1 ∧ iter 277 771395489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85710610 ↔ P 771395489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 276, value 2. -/
theorem cell5_meet : iter 276 85710610 = iter 276 771395489 := by
  decide +kernel
/-- Cell 6 at j = 2325: u = 99 + 2325*128 = 297699, B = 171474706, arrivals 159/137. -/
theorem cell6_arrivals :
    iter 159 171474706 = 1 ∧ iter 137 1543272353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171474706 ↔ P 1543272353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 171474706 = iter 158 1543272353 := by
  decide +kernel
/-- Cell 7 at j = 2325: u = 35 + 2325*256 = 595235, B = 342855442, arrivals 176/119. -/
theorem cell7_arrivals :
    iter 176 342855442 = 1 ∧ iter 119 3085698977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342855442 ↔ P 3085698977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 342855442 ≠ iter k 3085698977 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2325: u = 419 + 2325*512 = 1190819, B = 685911826, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 685911826 = 1 ∧ iter 139 6173206433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685911826 ↔ P 6173206433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 28969580. -/
theorem cell8_meet : iter 22 685911826 = iter 22 6173206433 := by
  decide +kernel
/-- Cell 9 at j = 2325: u = 675 + 2325*1024 = 2381475, B = 1371729682, arrivals 105/121. -/
theorem cell9_arrivals :
    iter 105 1371729682 = 1 ∧ iter 121 12345567137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1371729682 ↔ P 12345567137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 120, value 2. -/
theorem cell9_meet : iter 120 1371729682 = iter 120 12345567137 := by
  decide +kernel
/-- Cell 10 at j = 2325: u = 163 + 2325*2048 = 4761763, B = 2742775570, arrivals 198/271. -/
theorem cell10_arrivals :
    iter 198 2742775570 = 1 ∧ iter 271 24684980129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2742775570 ↔ P 24684980129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2742775570 ≠ iter k 24684980129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2325: u = 1187 + 2325*4096 = 9524387, B = 5486046994, arrivals 123/180. -/
theorem cell11_arrivals :
    iter 123 5486046994 = 1 ∧ iter 180 49374422945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5486046994 ↔ P 49374422945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5486046994 ≠ iter k 49374422945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2325: u = 7331 + 2325*8192 = 19053731, B = 10974949138, arrivals 124/162. -/
theorem cell12_arrivals :
    iter 124 10974949138 = 1 ∧ iter 162 98774542241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10974949138 ↔ P 98774542241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 10974949138 = iter 161 98774542241 := by
  decide +kernel
/-- Cell 13 at j = 2325: u = 3235 + 2325*16384 = 38096035, B = 21943316242, arrivals 163/125. -/
theorem cell13_arrivals :
    iter 163 21943316242 = 1 ∧ iter 125 197489846177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21943316242 ↔ P 197489846177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 162, value 2. -/
theorem cell13_meet : iter 162 21943316242 = iter 162 197489846177 := by
  decide +kernel
/-- Cell 14 at j = 2325: u = 11427 + 2325*32768 = 76197027, B = 43889487634, arrivals 183/183. -/
theorem cell14_arrivals :
    iter 183 43889487634 = 1 ∧ iter 183 395005388705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43889487634 ↔ P 395005388705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 52193576. -/
theorem cell14_meet : iter 43 43889487634 = iter 43 395005388705 := by
  decide +kernel
/-- Cell 16 at j = 2325: u = 27811 + 2325*131072 = 304770211, B = 175547641618, arrivals 128/166. -/
theorem cell16_arrivals :
    iter 128 175547641618 = 1 ∧ iter 166 1579928774561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175547641618 ↔ P 1579928774561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 165, value 2. -/
theorem cell16_meet : iter 165 175547641618 = iter 165 1579928774561 := by
  decide +kernel
/-- Cell 17 at j = 2325: u = 224419 + 2325*262144 = 609709219, B = 351192510226, arrivals 129/129. -/
theorem cell17_arrivals :
    iter 129 351192510226 = 1 ∧ iter 129 3160732592033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351192510226 ↔ P 3160732592033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 88, value 124166. -/
theorem cell17_meet : iter 88 351192510226 = iter 88 3160732592033 := by
  decide +kernel
/-- Cell 18 at j = 2325: u = 93347 + 2325*524288 = 1219062947, B = 702180257554, arrivals 130/244. -/
theorem cell18_arrivals :
    iter 130 702180257554 = 1 ∧ iter 244 6319622317985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702180257554 ↔ P 6319622317985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 702180257554 = iter 243 6319622317985 := by
  decide +kernel
/-- Cell 28 at j = 2325: u = 409824419 + 2325*452984832 = 1053599558819, B = 606873345879826, arrivals 173/176. -/
theorem cell28_arrivals :
    iter 173 606873345879826 = 1 ∧ iter 176 5461860112918433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606873345879826 ↔ P 5461860112918433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 606873345879826 ≠ iter k 5461860112918433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2325: [2, 4, 7, 10, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10717714 ≠ iter k 96459425 ∧
    iter k 42865426 ≠ iter k 385788833 ∧
    iter k 342855442 ≠ iter k 3085698977 ∧
    iter k 2742775570 ≠ iter k 24684980129 ∧
    iter k 5486046994 ≠ iter k 49374422945 ∧
    iter k 606873345879826 ≠ iter k 5461860112918433 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2325

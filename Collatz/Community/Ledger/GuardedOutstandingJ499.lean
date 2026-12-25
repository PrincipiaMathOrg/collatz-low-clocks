set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 499.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 499, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 499 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 499.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ499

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










/-- Cell 0 at j = 499: u = 0 + 499*2 = 998, B = 574930, arrivals 124/143. -/
theorem cell0_arrivals :
    iter 124 574930 = 1 ∧ iter 143 5174369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574930 ↔ P 5174369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 574930 ≠ iter k 5174369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 499: u = 1 + 499*4 = 1997, B = 1150354, arrivals 68/125. -/
theorem cell1_arrivals :
    iter 68 1150354 = 1 ∧ iter 125 10353185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150354 ↔ P 10353185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1150354 ≠ iter k 10353185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 499: u = 7 + 499*8 = 3999, B = 2303506, arrivals 145/145. -/
theorem cell2_arrivals :
    iter 145 2303506 = 1 ∧ iter 145 20731553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2303506 ↔ P 20731553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 79, value 47. -/
theorem cell2_meet : iter 79 2303506 = iter 79 20731553 := by
  decide +kernel
/-- Cell 3 at j = 499: u = 11 + 499*16 = 7995, B = 4605202, arrivals 73/146. -/
theorem cell3_arrivals :
    iter 73 4605202 = 1 ∧ iter 146 41446817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4605202 ↔ P 41446817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4605202 ≠ iter k 41446817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 499: u = 19 + 499*32 = 15987, B = 9208594, arrivals 147/109. -/
theorem cell4_arrivals :
    iter 147 9208594 = 1 ∧ iter 109 82877345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9208594 ↔ P 82877345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 9208594 = iter 146 82877345 := by
  decide +kernel
/-- Cell 5 at j = 499: u = 3 + 499*64 = 31939, B = 18396946, arrivals 148/102. -/
theorem cell5_arrivals :
    iter 148 18396946 = 1 ∧ iter 102 165572513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18396946 ↔ P 165572513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 147, value 2. -/
theorem cell5_meet : iter 147 18396946 = iter 147 165572513 := by
  decide +kernel
/-- Cell 6 at j = 499: u = 99 + 499*128 = 63971, B = 36847378, arrivals 187/149. -/
theorem cell6_arrivals :
    iter 187 36847378 = 1 ∧ iter 149 331626401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36847378 ↔ P 331626401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 186, value 2. -/
theorem cell6_meet : iter 186 36847378 = iter 186 331626401 := by
  decide +kernel
/-- Cell 7 at j = 499: u = 35 + 499*256 = 127779, B = 73600786, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 73600786 = 1 ∧ iter 104 662407073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73600786 ↔ P 662407073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 24868316. -/
theorem cell7_meet : iter 19 73600786 = iter 19 662407073 := by
  decide +kernel
/-- Cell 8 at j = 499: u = 419 + 499*512 = 255907, B = 147402514, arrivals 113/143. -/
theorem cell8_arrivals :
    iter 113 147402514 = 1 ∧ iter 143 1326622625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147402514 ↔ P 1326622625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 142, value 2. -/
theorem cell8_meet : iter 142 147402514 = iter 142 1326622625 := by
  decide +kernel
/-- Cell 9 at j = 499: u = 675 + 499*1024 = 511651, B = 294711058, arrivals 152/114. -/
theorem cell9_arrivals :
    iter 152 294711058 = 1 ∧ iter 114 2652399521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294711058 ↔ P 2652399521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 151, value 2. -/
theorem cell9_meet : iter 151 294711058 = iter 151 2652399521 := by
  decide +kernel
/-- Cell 10 at j = 499: u = 163 + 499*2048 = 1022115, B = 588738322, arrivals 134/107. -/
theorem cell10_arrivals :
    iter 134 588738322 = 1 ∧ iter 107 5298644897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588738322 ↔ P 5298644897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 588738322 ≠ iter k 5298644897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 499: u = 1187 + 499*4096 = 2045091, B = 1177972498, arrivals 108/146. -/
theorem cell11_arrivals :
    iter 108 1177972498 = 1 ∧ iter 146 10601752481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1177972498 ↔ P 10601752481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 145, value 2. -/
theorem cell11_meet : iter 145 1177972498 = iter 145 10601752481 := by
  decide +kernel
/-- Cell 12 at j = 499: u = 7331 + 499*8192 = 4095139, B = 2358800146, arrivals 163/131. -/
theorem cell12_arrivals :
    iter 163 2358800146 = 1 ∧ iter 131 21229201313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2358800146 ↔ P 21229201313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 2358800146 = iter 162 21229201313 := by
  decide +kernel
/-- Cell 13 at j = 499: u = 3235 + 499*16384 = 8178851, B = 4711018258, arrivals 240/110. -/
theorem cell13_arrivals :
    iter 240 4711018258 = 1 ∧ iter 110 42399164321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4711018258 ↔ P 42399164321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 239, value 2. -/
theorem cell13_meet : iter 239 4711018258 = iter 239 42399164321 := by
  decide +kernel
/-- Cell 14 at j = 499: u = 11427 + 499*32768 = 16362659, B = 9424891666, arrivals 84/111. -/
theorem cell14_arrivals :
    iter 84 9424891666 = 1 ∧ iter 111 84824024993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9424891666 ↔ P 84824024993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9424891666 ≠ iter k 84824024993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 499: u = 27811 + 499*131072 = 65432739, B = 37689257746, arrivals 219/219. -/
theorem cell16_arrivals :
    iter 219 37689257746 = 1 ∧ iter 219 339203319713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37689257746 ↔ P 339203319713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 44820236. -/
theorem cell16_meet : iter 43 37689257746 = iter 43 339203319713 := by
  decide +kernel
/-- Cell 17 at j = 499: u = 224419 + 499*262144 = 131034275, B = 75475742482, arrivals 136/122. -/
theorem cell17_arrivals :
    iter 136 75475742482 = 1 ∧ iter 122 679281682337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75475742482 ↔ P 679281682337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 135, value 2. -/
theorem cell17_meet : iter 135 75475742482 = iter 135 679281682337 := by
  decide +kernel
/-- Cell 18 at j = 499: u = 93347 + 499*524288 = 261713059, B = 150746722066, arrivals 77/104. -/
theorem cell18_arrivals :
    iter 77 150746722066 = 1 ∧ iter 104 1356720498593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150746722066 ↔ P 1356720498593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 150746722066 ≠ iter k 1356720498593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 499: u = 409824419 + 499*452984832 = 226449255587, B = 130434771218194, arrivals 342/242. -/
theorem cell28_arrivals :
    iter 342 130434771218194 = 1 ∧ iter 242 1173912940963745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130434771218194 ↔ P 1173912940963745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 341, value 2. -/
theorem cell28_meet : iter 341 130434771218194 = iter 341 1173912940963745 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 499: [0, 1, 3, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 574930 ≠ iter k 5174369 ∧
    iter k 1150354 ≠ iter k 10353185 ∧
    iter k 4605202 ≠ iter k 41446817 ∧
    iter k 588738322 ≠ iter k 5298644897 ∧
    iter k 9424891666 ≠ iter k 84824024993 ∧
    iter k 150746722066 ≠ iter k 1356720498593 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ499

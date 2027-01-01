set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2696.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2696, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2696 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2696.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2696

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










/-- Cell 0 at j = 2696: u = 0 + 2696*2 = 5392, B = 3105874, arrivals 90/90. -/
theorem cell0_arrivals :
    iter 90 3105874 = 1 ∧ iter 90 27952865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3105874 ↔ P 27952865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 249032. -/
theorem cell0_meet : iter 29 3105874 = iter 29 27952865 := by
  decide +kernel
/-- Cell 1 at j = 2696: u = 1 + 2696*4 = 10785, B = 6212242, arrivals 102/121. -/
theorem cell1_arrivals :
    iter 102 6212242 = 1 ∧ iter 121 55910177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6212242 ↔ P 55910177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6212242 ≠ iter k 55910177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2696: u = 7 + 2696*8 = 21575, B = 12427282, arrivals 122/122. -/
theorem cell2_arrivals :
    iter 122 12427282 = 1 ∧ iter 122 111845537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12427282 ↔ P 111845537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 76, value 668. -/
theorem cell2_meet : iter 76 12427282 = iter 76 111845537 := by
  decide +kernel
/-- Cell 3 at j = 2696: u = 11 + 2696*16 = 43147, B = 24852754, arrivals 196/112. -/
theorem cell3_arrivals :
    iter 196 24852754 = 1 ∧ iter 112 223674785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24852754 ↔ P 223674785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 195, value 2. -/
theorem cell3_meet : iter 195 24852754 = iter 195 223674785 := by
  decide +kernel
/-- Cell 4 at j = 2696: u = 19 + 2696*32 = 86291, B = 49703698, arrivals 94/94. -/
theorem cell4_arrivals :
    iter 94 49703698 = 1 ∧ iter 94 447333281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49703698 ↔ P 447333281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 16625. -/
theorem cell4_meet : iter 48 49703698 = iter 48 447333281 := by
  decide +kernel
/-- Cell 5 at j = 2696: u = 3 + 2696*64 = 172547, B = 99387154, arrivals 171/255. -/
theorem cell5_arrivals :
    iter 171 99387154 = 1 ∧ iter 255 894484385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99387154 ↔ P 894484385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 254, value 2. -/
theorem cell5_meet : iter 254 99387154 = iter 254 894484385 := by
  decide +kernel
/-- Cell 6 at j = 2696: u = 99 + 2696*128 = 345187, B = 198827794, arrivals 115/172. -/
theorem cell6_arrivals :
    iter 115 198827794 = 1 ∧ iter 172 1789450145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198827794 ↔ P 1789450145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 198827794 ≠ iter k 1789450145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2696: u = 35 + 2696*256 = 690211, B = 397561618, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 397561618 = 1 ∧ iter 127 3578054561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397561618 ↔ P 3578054561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39801053. -/
theorem cell7_meet : iter 16 397561618 = iter 16 3578054561 := by
  decide +kernel
/-- Cell 8 at j = 2696: u = 419 + 2696*512 = 1380771, B = 795324178, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 795324178 = 1 ∧ iter 128 7157917601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795324178 ↔ P 7157917601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 59716667. -/
theorem cell8_meet : iter 18 795324178 = iter 18 7157917601 := by
  decide +kernel
/-- Cell 9 at j = 2696: u = 675 + 2696*1024 = 2761379, B = 1590554386, arrivals 221/221. -/
theorem cell9_arrivals :
    iter 221 1590554386 = 1 ∧ iter 221 14314989473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1590554386 ↔ P 14314989473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 33588641. -/
theorem cell9_meet : iter 23 1590554386 = iter 23 14314989473 := by
  decide +kernel
/-- Cell 10 at j = 2696: u = 163 + 2696*2048 = 5521571, B = 3180424978, arrivals 100/222. -/
theorem cell10_arrivals :
    iter 100 3180424978 = 1 ∧ iter 222 28623824801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3180424978 ↔ P 28623824801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 3180424978 = iter 221 28623824801 := by
  decide +kernel
/-- Cell 11 at j = 2696: u = 1187 + 2696*4096 = 11044003, B = 6361345810, arrivals 120/101. -/
theorem cell11_arrivals :
    iter 120 6361345810 = 1 ∧ iter 101 57252112289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6361345810 ↔ P 57252112289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6361345810 ≠ iter k 57252112289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2696: u = 7331 + 2696*8192 = 22092963, B = 12725546770, arrivals 132/132. -/
theorem cell12_arrivals :
    iter 132 12725546770 = 1 ∧ iter 132 114529920929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12725546770 ↔ P 114529920929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 53264. -/
theorem cell12_meet : iter 67 12725546770 = iter 67 114529920929 := by
  decide +kernel
/-- Cell 13 at j = 2696: u = 3235 + 2696*16384 = 44174499, B = 25444511506, arrivals 133/263. -/
theorem cell13_arrivals :
    iter 133 25444511506 = 1 ∧ iter 263 229000603553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25444511506 ↔ P 229000603553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 262, value 2. -/
theorem cell13_meet : iter 262 25444511506 = iter 262 229000603553 := by
  decide +kernel
/-- Cell 14 at j = 2696: u = 11427 + 2696*32768 = 88353955, B = 50891878162, arrivals 180/180. -/
theorem cell14_arrivals :
    iter 180 50891878162 = 1 ∧ iter 180 458026903457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50891878162 ↔ P 458026903457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 85, value 431831. -/
theorem cell14_meet : iter 85 50891878162 = iter 85 458026903457 := by
  decide +kernel
/-- Cell 16 at j = 2696: u = 27811 + 2696*131072 = 353397923, B = 203557203730, arrivals 163/125. -/
theorem cell16_arrivals :
    iter 163 203557203730 = 1 ∧ iter 125 1832014833569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203557203730 ↔ P 1832014833569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 162, value 2. -/
theorem cell16_meet : iter 162 203557203730 = iter 162 1832014833569 := by
  decide +kernel
/-- Cell 17 at j = 2696: u = 224419 + 2696*262144 = 706964643, B = 407211634450, arrivals 229/205. -/
theorem cell17_arrivals :
    iter 229 407211634450 = 1 ∧ iter 205 3664904710049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407211634450 ↔ P 3664904710049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 407211634450 = iter 228 3664904710049 := by
  decide +kernel
/-- Cell 18 at j = 2696: u = 93347 + 2696*524288 = 1413573795, B = 814218506002, arrivals 108/211. -/
theorem cell18_arrivals :
    iter 108 814218506002 = 1 ∧ iter 211 7327966554017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814218506002 ↔ P 7327966554017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 814218506002 ≠ iter k 7327966554017 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2696: u = 409824419 + 2696*452984832 = 1221656931491, B = 703674392538898, arrivals 162/162. -/
theorem cell28_arrivals :
    iter 162 703674392538898 = 1 ∧ iter 162 6333069532850081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 703674392538898 ↔ P 6333069532850081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 4137074696. -/
theorem cell28_meet : iter 57 703674392538898 = iter 57 6333069532850081 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2696: [1, 6, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6212242 ≠ iter k 55910177 ∧
    iter k 198827794 ≠ iter k 1789450145 ∧
    iter k 6361345810 ≠ iter k 57252112289 ∧
    iter k 814218506002 ≠ iter k 7327966554017 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2696

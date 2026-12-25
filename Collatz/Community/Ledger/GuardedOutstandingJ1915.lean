set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1915.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1915, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1915 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1915.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1915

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










/-- Cell 0 at j = 1915: u = 0 + 1915*2 = 3830, B = 2206162, arrivals 91/118. -/
theorem cell0_arrivals :
    iter 91 2206162 = 1 ∧ iter 118 19855457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2206162 ↔ P 19855457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2206162 ≠ iter k 19855457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1915: u = 1 + 1915*4 = 7661, B = 4412818, arrivals 65/165. -/
theorem cell1_arrivals :
    iter 65 4412818 = 1 ∧ iter 165 39715361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4412818 ↔ P 39715361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 164, value 2. -/
theorem cell1_meet : iter 164 4412818 = iter 164 39715361 := by
  decide +kernel
/-- Cell 2 at j = 1915: u = 7 + 1915*8 = 15327, B = 8828434, arrivals 101/128. -/
theorem cell2_arrivals :
    iter 101 8828434 = 1 ∧ iter 128 79455905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8828434 ↔ P 79455905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8828434 ≠ iter k 79455905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1915: u = 11 + 1915*16 = 30651, B = 17655058, arrivals 129/197. -/
theorem cell3_arrivals :
    iter 129 17655058 = 1 ∧ iter 197 158895521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17655058 ↔ P 158895521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 196, value 2. -/
theorem cell3_meet : iter 196 17655058 = iter 196 158895521 := by
  decide +kernel
/-- Cell 4 at j = 1915: u = 19 + 1915*32 = 61299, B = 35308306, arrivals 130/141. -/
theorem cell4_arrivals :
    iter 130 35308306 = 1 ∧ iter 141 317774753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35308306 ↔ P 317774753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35308306 ≠ iter k 317774753 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1915: u = 3 + 1915*64 = 122563, B = 70596370, arrivals 123/104. -/
theorem cell5_arrivals :
    iter 123 70596370 = 1 ∧ iter 104 635367329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70596370 ↔ P 635367329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70596370 ≠ iter k 635367329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1915: u = 99 + 1915*128 = 245219, B = 141246226, arrivals 132/143. -/
theorem cell6_arrivals :
    iter 132 141246226 = 1 ∧ iter 143 1271216033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141246226 ↔ P 1271216033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 141246226 ≠ iter k 1271216033 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1915: u = 35 + 1915*256 = 490275, B = 282398482, arrivals 182/182. -/
theorem cell7_arrivals :
    iter 182 282398482 = 1 ∧ iter 182 2541586337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282398482 ↔ P 2541586337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 214688495. -/
theorem cell7_meet : iter 21 282398482 = iter 21 2541586337 := by
  decide +kernel
/-- Cell 8 at j = 1915: u = 419 + 1915*512 = 980899, B = 564997906, arrivals 248/107. -/
theorem cell8_arrivals :
    iter 248 564997906 = 1 ∧ iter 107 5084981153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564997906 ↔ P 5084981153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 564997906 ≠ iter k 5084981153 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1915: u = 675 + 1915*1024 = 1961635, B = 1129901842, arrivals 146/135. -/
theorem cell9_arrivals :
    iter 146 1129901842 = 1 ∧ iter 135 10169116577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1129901842 ↔ P 10169116577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1129901842 ≠ iter k 10169116577 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1915: u = 163 + 1915*2048 = 3922083, B = 2259119890, arrivals 90/90. -/
theorem cell10_arrivals :
    iter 90 2259119890 = 1 ∧ iter 90 20332079009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2259119890 ↔ P 20332079009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 60, value 134480. -/
theorem cell10_meet : iter 60 2259119890 = iter 60 20332079009 := by
  decide +kernel
/-- Cell 11 at j = 1915: u = 1187 + 1915*4096 = 7845027, B = 4518735634, arrivals 175/137. -/
theorem cell11_arrivals :
    iter 175 4518735634 = 1 ∧ iter 137 40668620705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4518735634 ↔ P 40668620705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 174, value 2. -/
theorem cell11_meet : iter 174 4518735634 = iter 174 40668620705 := by
  decide +kernel
/-- Cell 12 at j = 1915: u = 7331 + 1915*8192 = 15695011, B = 9040326418, arrivals 252/138. -/
theorem cell12_arrivals :
    iter 252 9040326418 = 1 ∧ iter 138 81362937761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9040326418 ↔ P 81362937761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 251, value 2. -/
theorem cell12_meet : iter 251 9040326418 = iter 251 81362937761 := by
  decide +kernel
/-- Cell 13 at j = 1915: u = 3235 + 1915*16384 = 31378595, B = 18074070802, arrivals 177/177. -/
theorem cell13_arrivals :
    iter 177 18074070802 = 1 ∧ iter 177 162666637217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18074070802 ↔ P 162666637217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 71, value 3446774. -/
theorem cell13_meet : iter 71 18074070802 = iter 71 162666637217 := by
  decide +kernel
/-- Cell 14 at j = 1915: u = 11427 + 1915*32768 = 62762147, B = 36150996754, arrivals 216/262. -/
theorem cell14_arrivals :
    iter 216 36150996754 = 1 ∧ iter 262 325358970785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36150996754 ↔ P 325358970785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 261, value 2. -/
theorem cell14_meet : iter 261 36150996754 = iter 261 325358970785 := by
  decide +kernel
/-- Cell 16 at j = 1915: u = 27811 + 1915*131072 = 251030691, B = 144593678098, arrivals 142/142. -/
theorem cell16_arrivals :
    iter 142 144593678098 = 1 ∧ iter 142 1301343102881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144593678098 ↔ P 1301343102881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 286262516. -/
theorem cell16_meet : iter 28 144593678098 = iter 28 1301343102881 := by
  decide +kernel
/-- Cell 17 at j = 1915: u = 224419 + 1915*262144 = 502230179, B = 289284583186, arrivals 219/219. -/
theorem cell17_arrivals :
    iter 219 289284583186 = 1 ∧ iter 219 2603561248673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289284583186 ↔ P 2603561248673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 126, value 1298. -/
theorem cell17_meet : iter 126 289284583186 = iter 126 2603561248673 := by
  decide +kernel
/-- Cell 18 at j = 1915: u = 93347 + 1915*524288 = 1004104867, B = 578364403474, arrivals 128/182. -/
theorem cell18_arrivals :
    iter 128 578364403474 = 1 ∧ iter 182 5205279631265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578364403474 ↔ P 5205279631265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 181, value 2. -/
theorem cell18_meet : iter 181 578364403474 = iter 181 5205279631265 := by
  decide +kernel
/-- Cell 28 at j = 1915: u = 409824419 + 1915*452984832 = 867875777699, B = 499896447954706, arrivals 217/217. -/
theorem cell28_arrivals :
    iter 217 499896447954706 = 1 ∧ iter 217 4499068031592353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499896447954706 ↔ P 4499068031592353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 222929660249. -/
theorem cell28_meet : iter 46 499896447954706 = iter 46 4499068031592353 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1915: [0, 2, 4, 5, 6, 8, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2206162 ≠ iter k 19855457 ∧
    iter k 8828434 ≠ iter k 79455905 ∧
    iter k 35308306 ≠ iter k 317774753 ∧
    iter k 70596370 ≠ iter k 635367329 ∧
    iter k 141246226 ≠ iter k 1271216033 ∧
    iter k 564997906 ≠ iter k 5084981153 ∧
    iter k 1129901842 ≠ iter k 10169116577 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ1915

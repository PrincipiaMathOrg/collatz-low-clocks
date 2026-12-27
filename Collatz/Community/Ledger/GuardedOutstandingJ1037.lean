set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1037.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1037, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1037 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1037.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1037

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










/-- Cell 0 at j = 1037: u = 0 + 1037*2 = 2074, B = 1194706, arrivals 98/171. -/
theorem cell0_arrivals :
    iter 98 1194706 = 1 ∧ iter 171 10752353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194706 ↔ P 10752353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1194706 ≠ iter k 10752353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1037: u = 1 + 1037*4 = 4149, B = 2389906, arrivals 69/107. -/
theorem cell1_arrivals :
    iter 69 2389906 = 1 ∧ iter 107 21509153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2389906 ↔ P 21509153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 2389906 = iter 106 21509153 := by
  decide +kernel
/-- Cell 2 at j = 1037: u = 7 + 1037*8 = 8303, B = 4782610, arrivals 100/154. -/
theorem cell2_arrivals :
    iter 100 4782610 = 1 ∧ iter 154 43043489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4782610 ↔ P 43043489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 4782610 = iter 153 43043489 := by
  decide +kernel
/-- Cell 3 at j = 1037: u = 11 + 1037*16 = 16603, B = 9563410, arrivals 166/174. -/
theorem cell3_arrivals :
    iter 166 9563410 = 1 ∧ iter 174 86070689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9563410 ↔ P 86070689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 9563410 = iter 173 86070689 := by
  decide +kernel
/-- Cell 4 at j = 1037: u = 19 + 1037*32 = 33203, B = 19125010, arrivals 156/129. -/
theorem cell4_arrivals :
    iter 156 19125010 = 1 ∧ iter 129 172125089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19125010 ↔ P 172125089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19125010 ≠ iter k 172125089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1037: u = 3 + 1037*64 = 66371, B = 38229778, arrivals 222/157. -/
theorem cell5_arrivals :
    iter 222 38229778 = 1 ∧ iter 157 344068001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38229778 ↔ P 344068001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 38229778 ≠ iter k 344068001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1037: u = 99 + 1037*128 = 132835, B = 76513042, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 76513042 = 1 ∧ iter 101 688617377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76513042 ↔ P 688617377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 641. -/
theorem cell6_meet : iter 66 76513042 = iter 66 688617377 := by
  decide +kernel
/-- Cell 7 at j = 1037: u = 35 + 1037*256 = 265507, B = 152932114, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 152932114 = 1 ∧ iter 102 1376389025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152932114 ↔ P 1376389025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 34, value 383195. -/
theorem cell7_meet : iter 34 152932114 = iter 34 1376389025 := by
  decide +kernel
/-- Cell 8 at j = 1037: u = 419 + 1037*512 = 531363, B = 306065170, arrivals 103/95. -/
theorem cell8_arrivals :
    iter 103 306065170 = 1 ∧ iter 95 2754586529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306065170 ↔ P 2754586529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 102, value 2. -/
theorem cell8_meet : iter 102 306065170 = iter 102 2754586529 := by
  decide +kernel
/-- Cell 9 at j = 1037: u = 675 + 1037*1024 = 1062563, B = 612036370, arrivals 96/104. -/
theorem cell9_arrivals :
    iter 96 612036370 = 1 ∧ iter 104 5508327329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612036370 ↔ P 5508327329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 2. -/
theorem cell9_meet : iter 103 612036370 = iter 103 5508327329 := by
  decide +kernel
/-- Cell 10 at j = 1037: u = 163 + 1037*2048 = 2123939, B = 1223388946, arrivals 105/219. -/
theorem cell10_arrivals :
    iter 105 1223388946 = 1 ∧ iter 219 11010500513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1223388946 ↔ P 11010500513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 1223388946 = iter 218 11010500513 := by
  decide +kernel
/-- Cell 11 at j = 1037: u = 1187 + 1037*4096 = 4248739, B = 2447273746, arrivals 163/158. -/
theorem cell11_arrivals :
    iter 163 2447273746 = 1 ∧ iter 158 22025463713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2447273746 ↔ P 22025463713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2447273746 ≠ iter k 22025463713 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1037: u = 7331 + 1037*8192 = 8502435, B = 4897402642, arrivals 110/137. -/
theorem cell12_arrivals :
    iter 110 4897402642 = 1 ∧ iter 137 44076623777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4897402642 ↔ P 44076623777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4897402642 ≠ iter k 44076623777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1037: u = 3235 + 1037*16384 = 16993443, B = 9788223250, arrivals 165/222. -/
theorem cell13_arrivals :
    iter 165 9788223250 = 1 ∧ iter 222 88094009249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9788223250 ↔ P 88094009249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9788223250 ≠ iter k 88094009249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1037: u = 11427 + 1037*32768 = 33991843, B = 19579301650, arrivals 147/185. -/
theorem cell14_arrivals :
    iter 147 19579301650 = 1 ∧ iter 185 176213714849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19579301650 ↔ P 176213714849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 19579301650 = iter 184 176213714849 := by
  decide +kernel
/-- Cell 16 at j = 1037: u = 27811 + 1037*131072 = 135949475, B = 78306897682, arrivals 149/225. -/
theorem cell16_arrivals :
    iter 149 78306897682 = 1 ∧ iter 225 704762079137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78306897682 ↔ P 704762079137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 224, value 2. -/
theorem cell16_meet : iter 224 78306897682 = iter 224 704762079137 := by
  decide +kernel
/-- Cell 17 at j = 1037: u = 224419 + 1037*262144 = 272067747, B = 156711022354, arrivals 161/142. -/
theorem cell17_arrivals :
    iter 161 156711022354 = 1 ∧ iter 142 1410399201185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156711022354 ↔ P 1410399201185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 156711022354 ≠ iter k 1410399201185 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1037: u = 93347 + 1037*524288 = 543780003, B = 313217281810, arrivals 151/227. -/
theorem cell18_arrivals :
    iter 151 313217281810 = 1 ∧ iter 227 2818955536289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313217281810 ↔ P 2818955536289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 313217281810 = iter 226 2818955536289 := by
  decide +kernel
/-- Cell 28 at j = 1037: u = 409824419 + 1037*452984832 = 470155095203, B = 270809334837010, arrivals 186/148. -/
theorem cell28_arrivals :
    iter 186 270809334837010 = 1 ∧ iter 148 2437284013533089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270809334837010 ↔ P 2437284013533089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 185, value 2. -/
theorem cell28_meet : iter 185 270809334837010 = iter 185 2437284013533089 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1037: [0, 4, 5, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1194706 ≠ iter k 10752353 ∧
    iter k 19125010 ≠ iter k 172125089 ∧
    iter k 38229778 ≠ iter k 344068001 ∧
    iter k 2447273746 ≠ iter k 22025463713 ∧
    iter k 4897402642 ≠ iter k 44076623777 ∧
    iter k 9788223250 ≠ iter k 88094009249 ∧
    iter k 156711022354 ≠ iter k 1410399201185 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1037

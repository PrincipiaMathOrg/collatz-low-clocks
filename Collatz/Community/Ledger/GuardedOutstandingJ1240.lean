set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1240.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1240, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1240 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1240.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1240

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










/-- Cell 0 at j = 1240: u = 0 + 1240*2 = 2480, B = 1428562, arrivals 84/100. -/
theorem cell0_arrivals :
    iter 84 1428562 = 1 ∧ iter 100 12857057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1428562 ↔ P 12857057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 1428562 = iter 99 12857057 := by
  decide +kernel
/-- Cell 1 at j = 1240: u = 1 + 1240*4 = 4961, B = 2857618, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 2857618 = 1 ∧ iter 101 25718561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2857618 ↔ P 25718561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 77, value 692. -/
theorem cell1_meet : iter 77 2857618 = iter 77 25718561 := by
  decide +kernel
/-- Cell 2 at j = 1240: u = 7 + 1240*8 = 9927, B = 5718034, arrivals 121/167. -/
theorem cell2_arrivals :
    iter 121 5718034 = 1 ∧ iter 167 51462305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5718034 ↔ P 51462305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 5718034 = iter 166 51462305 := by
  decide +kernel
/-- Cell 3 at j = 1240: u = 11 + 1240*16 = 19851, B = 11434258, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 11434258 = 1 ∧ iter 95 102908321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11434258 ↔ P 102908321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 20886032. -/
theorem cell3_meet : iter 34 11434258 = iter 34 102908321 := by
  decide +kernel
/-- Cell 4 at j = 1240: u = 19 + 1240*32 = 39699, B = 22866706, arrivals 123/72. -/
theorem cell4_arrivals :
    iter 123 22866706 = 1 ∧ iter 72 205800353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22866706 ↔ P 205800353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22866706 ≠ iter k 205800353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1240: u = 3 + 1240*64 = 79363, B = 45713170, arrivals 73/265. -/
theorem cell5_arrivals :
    iter 73 45713170 = 1 ∧ iter 265 411418529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45713170 ↔ P 411418529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 264, value 2. -/
theorem cell5_meet : iter 264 45713170 = iter 264 411418529 := by
  decide +kernel
/-- Cell 6 at j = 1240: u = 99 + 1240*128 = 158819, B = 91479826, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 91479826 = 1 ∧ iter 125 823318433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91479826 ↔ P 823318433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 14669849. -/
theorem cell6_meet : iter 28 91479826 = iter 28 823318433 := by
  decide +kernel
/-- Cell 7 at j = 1240: u = 35 + 1240*256 = 317475, B = 182865682, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 182865682 = 1 ∧ iter 164 1645791137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182865682 ↔ P 1645791137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18307217. -/
theorem cell7_meet : iter 16 182865682 = iter 16 1645791137 := by
  decide +kernel
/-- Cell 8 at j = 1240: u = 419 + 1240*512 = 635299, B = 365932306, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 365932306 = 1 ∧ iter 100 3293390753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365932306 ↔ P 3293390753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 27475913. -/
theorem cell8_meet : iter 18 365932306 = iter 18 3293390753 := by
  decide +kernel
/-- Cell 9 at j = 1240: u = 675 + 1240*1024 = 1270435, B = 731770642, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 731770642 = 1 ∧ iter 185 6585935777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731770642 ↔ P 6585935777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 4889495. -/
theorem cell9_meet : iter 31 731770642 = iter 31 6585935777 := by
  decide +kernel
/-- Cell 10 at j = 1240: u = 163 + 1240*2048 = 2539683, B = 1462857490, arrivals 64/148. -/
theorem cell10_arrivals :
    iter 64 1462857490 = 1 ∧ iter 148 13165717409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1462857490 ↔ P 13165717409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 1462857490 = iter 147 13165717409 := by
  decide +kernel
/-- Cell 11 at j = 1240: u = 1187 + 1240*4096 = 5080227, B = 2926210834, arrivals 79/111. -/
theorem cell11_arrivals :
    iter 79 2926210834 = 1 ∧ iter 111 26335897505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2926210834 ↔ P 26335897505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 110, value 2. -/
theorem cell11_meet : iter 110 2926210834 = iter 110 26335897505 := by
  decide +kernel
/-- Cell 12 at j = 1240: u = 7331 + 1240*8192 = 10165411, B = 5855276818, arrivals 188/150. -/
theorem cell12_arrivals :
    iter 188 5855276818 = 1 ∧ iter 150 52697491361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5855276818 ↔ P 52697491361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 5855276818 = iter 187 52697491361 := by
  decide +kernel
/-- Cell 13 at j = 1240: u = 3235 + 1240*16384 = 20319395, B = 11703971602, arrivals 170/189. -/
theorem cell13_arrivals :
    iter 170 11703971602 = 1 ∧ iter 189 105335744417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11703971602 ↔ P 105335744417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11703971602 ≠ iter k 105335744417 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1240: u = 11427 + 1240*32768 = 40643747, B = 23410798354, arrivals 179/144. -/
theorem cell14_arrivals :
    iter 179 23410798354 = 1 ∧ iter 144 210697185185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23410798354 ↔ P 210697185185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23410798354 ≠ iter k 210697185185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1240: u = 27811 + 1240*131072 = 162557091, B = 93632884498, arrivals 238/168. -/
theorem cell16_arrivals :
    iter 238 93632884498 = 1 ∧ iter 168 842695960481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93632884498 ↔ P 842695960481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 237, value 2. -/
theorem cell16_meet : iter 237 93632884498 = iter 237 842695960481 := by
  decide +kernel
/-- Cell 17 at j = 1240: u = 224419 + 1240*262144 = 325282979, B = 187362995986, arrivals 90/239. -/
theorem cell17_arrivals :
    iter 90 187362995986 = 1 ∧ iter 239 1686266963873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187362995986 ↔ P 1686266963873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 187362995986 ≠ iter k 1686266963873 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1240: u = 93347 + 1240*524288 = 650210467, B = 374521229074, arrivals 186/259. -/
theorem cell18_arrivals :
    iter 186 374521229074 = 1 ∧ iter 259 3370691061665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374521229074 ↔ P 3370691061665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 374521229074 ≠ iter k 3370691061665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1240: u = 409824419 + 1240*452984832 = 562111016099, B = 323775945273106, arrivals 245/199. -/
theorem cell28_arrivals :
    iter 245 323775945273106 = 1 ∧ iter 199 2913983507457953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323775945273106 ↔ P 2913983507457953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 323775945273106 = iter 244 2913983507457953 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1240: [4, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22866706 ≠ iter k 205800353 ∧
    iter k 11703971602 ≠ iter k 105335744417 ∧
    iter k 23410798354 ≠ iter k 210697185185 ∧
    iter k 187362995986 ≠ iter k 1686266963873 ∧
    iter k 374521229074 ≠ iter k 3370691061665 :=
  ⟨cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1240

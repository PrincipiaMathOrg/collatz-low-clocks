set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2348.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2348, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2348 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2348.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2348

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










/-- Cell 0 at j = 2348: u = 0 + 2348*2 = 4696, B = 2704978, arrivals 61/177. -/
theorem cell0_arrivals :
    iter 61 2704978 = 1 ∧ iter 177 24344801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2704978 ↔ P 24344801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 176, value 2. -/
theorem cell0_meet : iter 176 2704978 = iter 176 24344801 := by
  decide +kernel
/-- Cell 1 at j = 2348: u = 1 + 2348*4 = 9393, B = 5410450, arrivals 51/178. -/
theorem cell1_arrivals :
    iter 51 5410450 = 1 ∧ iter 178 48694049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5410450 ↔ P 48694049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5410450 ≠ iter k 48694049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2348: u = 7 + 2348*8 = 18791, B = 10823698, arrivals 63/163. -/
theorem cell2_arrivals :
    iter 63 10823698 = 1 ∧ iter 163 97413281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10823698 ↔ P 97413281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 10823698 = iter 162 97413281 := by
  decide +kernel
/-- Cell 3 at j = 2348: u = 11 + 2348*16 = 37579, B = 21645586, arrivals 96/180. -/
theorem cell3_arrivals :
    iter 96 21645586 = 1 ∧ iter 180 194810273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21645586 ↔ P 194810273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 21645586 = iter 179 194810273 := by
  decide +kernel
/-- Cell 4 at j = 2348: u = 19 + 2348*32 = 75155, B = 43289362, arrivals 81/54. -/
theorem cell4_arrivals :
    iter 81 43289362 = 1 ∧ iter 54 389604257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43289362 ↔ P 389604257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43289362 ≠ iter k 389604257 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2348: u = 3 + 2348*64 = 150275, B = 86558482, arrivals 98/155. -/
theorem cell5_arrivals :
    iter 98 86558482 = 1 ∧ iter 155 779026337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86558482 ↔ P 779026337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86558482 ≠ iter k 779026337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2348: u = 99 + 2348*128 = 300643, B = 173170450, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 173170450 = 1 ∧ iter 137 1558534049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173170450 ↔ P 1558534049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 14627756. -/
theorem cell6_meet : iter 21 173170450 = iter 21 1558534049 := by
  decide +kernel
/-- Cell 7 at j = 2348: u = 35 + 2348*256 = 601123, B = 346246930, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 346246930 = 1 ∧ iter 157 3116222369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346246930 ↔ P 3116222369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34663790. -/
theorem cell7_meet : iter 16 346246930 = iter 16 3116222369 := by
  decide +kernel
/-- Cell 8 at j = 2348: u = 419 + 2348*512 = 1202595, B = 692694802, arrivals 169/158. -/
theorem cell8_arrivals :
    iter 169 692694802 = 1 ∧ iter 158 6234253217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692694802 ↔ P 6234253217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 692694802 ≠ iter k 6234253217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2348: u = 675 + 2348*1024 = 2405027, B = 1385295634, arrivals 197/178. -/
theorem cell9_arrivals :
    iter 197 1385295634 = 1 ∧ iter 178 12467660705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1385295634 ↔ P 12467660705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1385295634 ≠ iter k 12467660705 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2348: u = 163 + 2348*2048 = 4808867, B = 2769907474, arrivals 103/125. -/
theorem cell10_arrivals :
    iter 103 2769907474 = 1 ∧ iter 125 24929167265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2769907474 ↔ P 24929167265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 124, value 2. -/
theorem cell10_meet : iter 124 2769907474 = iter 124 24929167265 := by
  decide +kernel
/-- Cell 11 at j = 2348: u = 1187 + 2348*4096 = 9618595, B = 5540310802, arrivals 161/161. -/
theorem cell11_arrivals :
    iter 161 5540310802 = 1 ∧ iter 161 49862797217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5540310802 ↔ P 49862797217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 2928251. -/
theorem cell11_meet : iter 41 5540310802 = iter 41 49862797217 := by
  decide +kernel
/-- Cell 12 at j = 2348: u = 7331 + 2348*8192 = 19242147, B = 11083476754, arrivals 143/143. -/
theorem cell12_arrivals :
    iter 143 11083476754 = 1 ∧ iter 143 99751290785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11083476754 ↔ P 99751290785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 94, value 4961. -/
theorem cell12_meet : iter 94 11083476754 = iter 94 99751290785 := by
  decide +kernel
/-- Cell 13 at j = 2348: u = 3235 + 2348*16384 = 38472867, B = 22160371474, arrivals 190/190. -/
theorem cell13_arrivals :
    iter 190 22160371474 = 1 ∧ iter 190 199443343265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22160371474 ↔ P 199443343265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 103, value 3430829. -/
theorem cell13_meet : iter 103 22160371474 = iter 103 199443343265 := by
  decide +kernel
/-- Cell 14 at j = 2348: u = 11427 + 2348*32768 = 76950691, B = 44323598098, arrivals 202/175. -/
theorem cell14_arrivals :
    iter 202 44323598098 = 1 ∧ iter 175 398912382881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44323598098 ↔ P 398912382881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44323598098 ≠ iter k 398912382881 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2348: u = 27811 + 2348*131072 = 307784867, B = 177284083474, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 177284083474 = 1 ∧ iter 131 1595556751265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177284083474 ↔ P 1595556751265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 86, value 83573. -/
theorem cell16_meet : iter 86 177284083474 = iter 86 1595556751265 := by
  decide +kernel
/-- Cell 17 at j = 2348: u = 224419 + 2348*262144 = 615738531, B = 354665393938, arrivals 94/132. -/
theorem cell17_arrivals :
    iter 94 354665393938 = 1 ∧ iter 132 3191988545441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354665393938 ↔ P 3191988545441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 131, value 2. -/
theorem cell17_meet : iter 131 354665393938 = iter 131 3191988545441 := by
  decide +kernel
/-- Cell 18 at j = 2348: u = 93347 + 2348*524288 = 1231121571, B = 709126024978, arrivals 133/133. -/
theorem cell18_arrivals :
    iter 133 709126024978 = 1 ∧ iter 133 6382134224801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709126024978 ↔ P 6382134224801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 891425. -/
theorem cell18_meet : iter 83 709126024978 = iter 83 6382134224801 := by
  decide +kernel
/-- Cell 28 at j = 2348: u = 409824419 + 2348*452984832 = 1064018209955, B = 612874488934162, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 612874488934162 = 1 ∧ iter 211 5515870400407457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612874488934162 ↔ P 5515870400407457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 161962908032. -/
theorem cell28_meet : iter 42 612874488934162 = iter 42 5515870400407457 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2348: [1, 4, 5, 8, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5410450 ≠ iter k 48694049 ∧
    iter k 43289362 ≠ iter k 389604257 ∧
    iter k 86558482 ≠ iter k 779026337 ∧
    iter k 692694802 ≠ iter k 6234253217 ∧
    iter k 1385295634 ≠ iter k 12467660705 ∧
    iter k 44323598098 ≠ iter k 398912382881 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2348

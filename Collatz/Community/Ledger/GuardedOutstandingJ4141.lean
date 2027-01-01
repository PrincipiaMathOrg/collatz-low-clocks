set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4141.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4141, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4141 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4141.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4141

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










/-- Cell 0 at j = 4141: u = 0 + 4141*2 = 8282, B = 4770514, arrivals 70/146. -/
theorem cell0_arrivals :
    iter 70 4770514 = 1 ∧ iter 146 42934625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4770514 ↔ P 42934625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4770514 = iter 145 42934625 := by
  decide +kernel
/-- Cell 1 at j = 4141: u = 1 + 4141*4 = 16565, B = 9541522, arrivals 155/174. -/
theorem cell1_arrivals :
    iter 155 9541522 = 1 ∧ iter 174 85873697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9541522 ↔ P 85873697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9541522 ≠ iter k 85873697 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4141: u = 7 + 4141*8 = 33135, B = 19085842, arrivals 118/213. -/
theorem cell2_arrivals :
    iter 118 19085842 = 1 ∧ iter 213 171772577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19085842 ↔ P 171772577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19085842 ≠ iter k 171772577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4141: u = 11 + 4141*16 = 66267, B = 38169874, arrivals 184/184. -/
theorem cell3_arrivals :
    iter 184 38169874 = 1 ∧ iter 184 343528865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38169874 ↔ P 343528865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 8272655. -/
theorem cell3_meet : iter 45 38169874 = iter 45 343528865 := by
  decide +kernel
/-- Cell 4 at j = 4141: u = 19 + 4141*32 = 132531, B = 76337938, arrivals 74/101. -/
theorem cell4_arrivals :
    iter 74 76337938 = 1 ∧ iter 101 687041441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76337938 ↔ P 687041441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76337938 ≠ iter k 687041441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4141: u = 3 + 4141*64 = 265027, B = 152655634, arrivals 178/178. -/
theorem cell5_arrivals :
    iter 178 152655634 = 1 ∧ iter 178 1373900705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152655634 ↔ P 1373900705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 2450774. -/
theorem cell5_meet : iter 44 152655634 = iter 44 1373900705 := by
  decide +kernel
/-- Cell 6 at j = 4141: u = 99 + 4141*128 = 530147, B = 305364754, arrivals 217/217. -/
theorem cell6_arrivals :
    iter 217 305364754 = 1 ∧ iter 217 2748282785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305364754 ↔ P 2748282785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 73, value 43679. -/
theorem cell6_meet : iter 73 305364754 = iter 73 2748282785 := by
  decide +kernel
/-- Cell 7 at j = 4141: u = 35 + 4141*256 = 1060131, B = 610635538, arrivals 245/180. -/
theorem cell7_arrivals :
    iter 245 610635538 = 1 ∧ iter 180 5495719841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610635538 ↔ P 5495719841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 610635538 ≠ iter k 5495719841 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4141: u = 419 + 4141*512 = 2120611, B = 1221472018, arrivals 219/162. -/
theorem cell8_arrivals :
    iter 219 1221472018 = 1 ∧ iter 162 10993248161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221472018 ↔ P 10993248161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1221472018 ≠ iter k 10993248161 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4141: u = 675 + 4141*1024 = 4241059, B = 2442850066, arrivals 109/201. -/
theorem cell9_arrivals :
    iter 109 2442850066 = 1 ∧ iter 201 21985650593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2442850066 ↔ P 21985650593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 2442850066 = iter 200 21985650593 := by
  decide +kernel
/-- Cell 10 at j = 4141: u = 163 + 4141*2048 = 8480931, B = 4885016338, arrivals 183/248. -/
theorem cell10_arrivals :
    iter 183 4885016338 = 1 ∧ iter 248 43965147041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4885016338 ↔ P 43965147041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4885016338 ≠ iter k 43965147041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4141: u = 1187 + 4141*4096 = 16962723, B = 9770528530, arrivals 165/249. -/
theorem cell11_arrivals :
    iter 165 9770528530 = 1 ∧ iter 249 87934756769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9770528530 ↔ P 87934756769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 248, value 2. -/
theorem cell11_meet : iter 248 9770528530 = iter 248 87934756769 := by
  decide +kernel
/-- Cell 12 at j = 4141: u = 7331 + 4141*8192 = 33930403, B = 19543912210, arrivals 128/166. -/
theorem cell12_arrivals :
    iter 128 19543912210 = 1 ∧ iter 166 175895209889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19543912210 ↔ P 175895209889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 19543912210 = iter 165 175895209889 := by
  decide +kernel
/-- Cell 13 at j = 4141: u = 3235 + 4141*16384 = 67849379, B = 39081242386, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 39081242386 = 1 ∧ iter 167 351731181473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39081242386 ↔ P 351731181473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 99259877. -/
theorem cell13_meet : iter 53 39081242386 = iter 53 351731181473 := by
  decide +kernel
/-- Cell 14 at j = 4141: u = 11427 + 4141*32768 = 135703715, B = 78165339922, arrivals 141/225. -/
theorem cell14_arrivals :
    iter 141 78165339922 = 1 ∧ iter 225 703488059297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78165339922 ↔ P 703488059297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 78165339922 = iter 224 703488059297 := by
  decide +kernel
/-- Cell 16 at j = 4141: u = 27811 + 4141*131072 = 542796963, B = 312651050770, arrivals 235/235. -/
theorem cell16_arrivals :
    iter 235 312651050770 = 1 ∧ iter 235 2813859456929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312651050770 ↔ P 2813859456929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 155, value 737633. -/
theorem cell16_meet : iter 155 312651050770 = iter 155 2813859456929 := by
  decide +kernel
/-- Cell 17 at j = 4141: u = 224419 + 4141*262144 = 1085762723, B = 625399328530, arrivals 198/190. -/
theorem cell17_arrivals :
    iter 198 625399328530 = 1 ∧ iter 190 5628593956769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625399328530 ↔ P 5628593956769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 625399328530 = iter 197 5628593956769 := by
  decide +kernel
/-- Cell 18 at j = 4141: u = 93347 + 4141*524288 = 2171169955, B = 1250593894162, arrivals 137/256. -/
theorem cell18_arrivals :
    iter 137 1250593894162 = 1 ∧ iter 256 11255345047457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1250593894162 ↔ P 11255345047457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1250593894162 ≠ iter k 11255345047457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4141: u = 409824419 + 4141*452984832 = 1876220013731, B = 1080702727909138, arrivals 204/142. -/
theorem cell28_arrivals :
    iter 204 1080702727909138 = 1 ∧ iter 142 9726324551182241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080702727909138 ↔ P 9726324551182241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 203, value 2. -/
theorem cell28_meet : iter 203 1080702727909138 = iter 203 9726324551182241 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4141: [1, 2, 4, 7, 8, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9541522 ≠ iter k 85873697 ∧
    iter k 19085842 ≠ iter k 171772577 ∧
    iter k 76337938 ≠ iter k 687041441 ∧
    iter k 610635538 ≠ iter k 5495719841 ∧
    iter k 1221472018 ≠ iter k 10993248161 ∧
    iter k 4885016338 ≠ iter k 43965147041 ∧
    iter k 1250593894162 ≠ iter k 11255345047457 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4141

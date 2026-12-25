set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2230.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2230, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2230 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2230.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2230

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










/-- Cell 0 at j = 2230: u = 0 + 2230*2 = 4460, B = 2569042, arrivals 42/153. -/
theorem cell0_arrivals :
    iter 42 2569042 = 1 ∧ iter 153 23121377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2569042 ↔ P 23121377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2569042 ≠ iter k 23121377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2230: u = 1 + 2230*4 = 8921, B = 5138578, arrivals 143/124. -/
theorem cell1_arrivals :
    iter 143 5138578 = 1 ∧ iter 124 46247201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5138578 ↔ P 46247201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5138578 ≠ iter k 46247201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2230: u = 7 + 2230*8 = 17847, B = 10279954, arrivals 144/190. -/
theorem cell2_arrivals :
    iter 144 10279954 = 1 ∧ iter 190 92519585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10279954 ↔ P 92519585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 189, value 2. -/
theorem cell2_meet : iter 189 10279954 = iter 189 92519585 := by
  decide +kernel
/-- Cell 3 at j = 2230: u = 11 + 2230*16 = 35691, B = 20558098, arrivals 153/153. -/
theorem cell3_arrivals :
    iter 153 20558098 = 1 ∧ iter 153 185022881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20558098 ↔ P 185022881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 260777. -/
theorem cell3_meet : iter 38 20558098 = iter 38 185022881 := by
  decide +kernel
/-- Cell 4 at j = 2230: u = 19 + 2230*32 = 71379, B = 41114386, arrivals 108/108. -/
theorem cell4_arrivals :
    iter 108 41114386 = 1 ∧ iter 108 370029473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41114386 ↔ P 370029473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 83, value 1397. -/
theorem cell4_meet : iter 83 41114386 = iter 83 370029473 := by
  decide +kernel
/-- Cell 5 at j = 2230: u = 3 + 2230*64 = 142723, B = 82208530, arrivals 185/166. -/
theorem cell5_arrivals :
    iter 185 82208530 = 1 ∧ iter 166 739876769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82208530 ↔ P 739876769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 82208530 ≠ iter k 739876769 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2230: u = 99 + 2230*128 = 285539, B = 164470546, arrivals 213/186. -/
theorem cell6_arrivals :
    iter 213 164470546 = 1 ∧ iter 186 1480234913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164470546 ↔ P 1480234913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 164470546 ≠ iter k 1480234913 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2230: u = 35 + 2230*256 = 570915, B = 328847122, arrivals 176/168. -/
theorem cell7_arrivals :
    iter 176 328847122 = 1 ∧ iter 168 2959624097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328847122 ↔ P 2959624097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 175, value 2. -/
theorem cell7_meet : iter 175 328847122 = iter 175 2959624097 := by
  decide +kernel
/-- Cell 8 at j = 2230: u = 419 + 2230*512 = 1142179, B = 657895186, arrivals 115/177. -/
theorem cell8_arrivals :
    iter 115 657895186 = 1 ∧ iter 177 5921056673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657895186 ↔ P 5921056673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 176, value 2. -/
theorem cell8_meet : iter 176 657895186 = iter 176 5921056673 := by
  decide +kernel
/-- Cell 9 at j = 2230: u = 675 + 2230*1024 = 2284195, B = 1315696402, arrivals 227/113. -/
theorem cell9_arrivals :
    iter 227 1315696402 = 1 ∧ iter 113 11841267617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1315696402 ↔ P 11841267617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 226, value 2. -/
theorem cell9_meet : iter 226 1315696402 = iter 226 11841267617 := by
  decide +kernel
/-- Cell 10 at j = 2230: u = 163 + 2230*2048 = 4567203, B = 2630709010, arrivals 114/179. -/
theorem cell10_arrivals :
    iter 114 2630709010 = 1 ∧ iter 179 23676381089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2630709010 ↔ P 23676381089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2630709010 ≠ iter k 23676381089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2230: u = 1187 + 2230*4096 = 9135267, B = 5261913874, arrivals 153/134. -/
theorem cell11_arrivals :
    iter 153 5261913874 = 1 ∧ iter 134 47357224865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5261913874 ↔ P 47357224865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5261913874 ≠ iter k 47357224865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2230: u = 7331 + 2230*8192 = 18275491, B = 10526682898, arrivals 116/119. -/
theorem cell12_arrivals :
    iter 116 10526682898 = 1 ∧ iter 119 94740146081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10526682898 ↔ P 94740146081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10526682898 ≠ iter k 94740146081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2230: u = 3235 + 2230*16384 = 36539555, B = 21046783762, arrivals 182/174. -/
theorem cell13_arrivals :
    iter 182 21046783762 = 1 ∧ iter 174 189421053857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21046783762 ↔ P 189421053857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 181, value 2. -/
theorem cell13_meet : iter 181 21046783762 = iter 181 189421053857 := by
  decide +kernel
/-- Cell 14 at j = 2230: u = 11427 + 2230*32768 = 73084067, B = 42096422674, arrivals 137/167. -/
theorem cell14_arrivals :
    iter 137 42096422674 = 1 ∧ iter 167 378867804065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42096422674 ↔ P 378867804065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 42096422674 = iter 166 378867804065 := by
  decide +kernel
/-- Cell 16 at j = 2230: u = 27811 + 2230*131072 = 292318371, B = 168375381778, arrivals 345/345. -/
theorem cell16_arrivals :
    iter 345 168375381778 = 1 ∧ iter 345 1515378436001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168375381778 ↔ P 1515378436001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 187506488. -/
theorem cell16_meet : iter 32 168375381778 = iter 32 1515378436001 := by
  decide +kernel
/-- Cell 17 at j = 2230: u = 224419 + 2230*262144 = 584805539, B = 336847990546, arrivals 121/186. -/
theorem cell17_arrivals :
    iter 121 336847990546 = 1 ∧ iter 186 3031631914913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336847990546 ↔ P 3031631914913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 336847990546 ≠ iter k 3031631914913 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2230: u = 93347 + 2230*524288 = 1169255587, B = 673491218194, arrivals 225/225. -/
theorem cell18_arrivals :
    iter 225 673491218194 = 1 ∧ iter 225 6061420963745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673491218194 ↔ P 6061420963745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 42, value 177981950. -/
theorem cell18_meet : iter 42 673491218194 = iter 42 6061420963745 := by
  decide +kernel
/-- Cell 28 at j = 2230: u = 409824419 + 2230*452984832 = 1010565999779, B = 582086015872786, arrivals 279/230. -/
theorem cell28_arrivals :
    iter 279 582086015872786 = 1 ∧ iter 230 5238774142855073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582086015872786 ↔ P 5238774142855073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 582086015872786 ≠ iter k 5238774142855073 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2230: [0, 1, 5, 6, 10, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2569042 ≠ iter k 23121377 ∧
    iter k 5138578 ≠ iter k 46247201 ∧
    iter k 82208530 ≠ iter k 739876769 ∧
    iter k 164470546 ≠ iter k 1480234913 ∧
    iter k 2630709010 ≠ iter k 23676381089 ∧
    iter k 5261913874 ≠ iter k 47357224865 ∧
    iter k 10526682898 ≠ iter k 94740146081 ∧
    iter k 336847990546 ≠ iter k 3031631914913 ∧
    iter k 582086015872786 ≠ iter k 5238774142855073 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2230

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1714.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1714, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1714 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1714.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1714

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










/-- Cell 0 at j = 1714: u = 0 + 1714*2 = 3428, B = 1974610, arrivals 121/186. -/
theorem cell0_arrivals :
    iter 121 1974610 = 1 ∧ iter 186 17771489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1974610 ↔ P 17771489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1974610 ≠ iter k 17771489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1714: u = 1 + 1714*4 = 6857, B = 3949714, arrivals 57/187. -/
theorem cell1_arrivals :
    iter 57 3949714 = 1 ∧ iter 187 35547425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3949714 ↔ P 35547425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 186, value 2. -/
theorem cell1_meet : iter 186 3949714 = iter 186 35547425 := by
  decide +kernel
/-- Cell 2 at j = 1714: u = 7 + 1714*8 = 13719, B = 7902226, arrivals 123/188. -/
theorem cell2_arrivals :
    iter 123 7902226 = 1 ∧ iter 188 71120033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7902226 ↔ P 71120033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7902226 ≠ iter k 71120033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1714: u = 11 + 1714*16 = 27435, B = 15802642, arrivals 116/116. -/
theorem cell3_arrivals :
    iter 116 15802642 = 1 ∧ iter 116 142223777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15802642 ↔ P 142223777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 38, value 601364. -/
theorem cell3_meet : iter 38 15802642 = iter 38 142223777 := by
  decide +kernel
/-- Cell 4 at j = 1714: u = 19 + 1714*32 = 54867, B = 31603474, arrivals 152/152. -/
theorem cell4_arrivals :
    iter 152 31603474 = 1 ∧ iter 152 284431265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31603474 ↔ P 284431265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 81, value 115850. -/
theorem cell4_meet : iter 81 31603474 = iter 81 284431265 := by
  decide +kernel
/-- Cell 5 at j = 1714: u = 3 + 1714*64 = 109699, B = 63186706, arrivals 91/91. -/
theorem cell5_arrivals :
    iter 91 63186706 = 1 ∧ iter 91 568680353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63186706 ↔ P 568680353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 2009. -/
theorem cell5_meet : iter 72 63186706 = iter 72 568680353 := by
  decide +kernel
/-- Cell 6 at j = 1714: u = 99 + 1714*128 = 219491, B = 126426898, arrivals 200/200. -/
theorem cell6_arrivals :
    iter 200 126426898 = 1 ∧ iter 200 1137842081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126426898 ↔ P 1137842081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 6007115. -/
theorem cell6_meet : iter 25 126426898 = iter 25 1137842081 := by
  decide +kernel
/-- Cell 7 at j = 1714: u = 35 + 1714*256 = 438819, B = 252759826, arrivals 93/120. -/
theorem cell7_arrivals :
    iter 93 252759826 = 1 ∧ iter 120 2274838433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252759826 ↔ P 2274838433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 252759826 ≠ iter k 2274838433 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1714: u = 419 + 1714*512 = 877987, B = 505720594, arrivals 194/194. -/
theorem cell8_arrivals :
    iter 194 505720594 = 1 ∧ iter 194 4551485345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505720594 ↔ P 4551485345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 85436714. -/
theorem cell8_meet : iter 20 505720594 = iter 20 4551485345 := by
  decide +kernel
/-- Cell 9 at j = 1714: u = 675 + 1714*1024 = 1755811, B = 1011347218, arrivals 122/157. -/
theorem cell9_arrivals :
    iter 122 1011347218 = 1 ∧ iter 157 9102124961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011347218 ↔ P 9102124961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1011347218 ≠ iter k 9102124961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1714: u = 163 + 1714*2048 = 3510435, B = 2022010642, arrivals 123/123. -/
theorem cell10_arrivals :
    iter 123 2022010642 = 1 ∧ iter 123 18198095777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2022010642 ↔ P 18198095777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 2404586. -/
theorem cell10_meet : iter 43 2022010642 = iter 43 18198095777 := by
  decide +kernel
/-- Cell 11 at j = 1714: u = 1187 + 1714*4096 = 7021731, B = 4044517138, arrivals 94/159. -/
theorem cell11_arrivals :
    iter 94 4044517138 = 1 ∧ iter 159 36400654241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4044517138 ↔ P 36400654241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4044517138 ≠ iter k 36400654241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1714: u = 7331 + 1714*8192 = 14048419, B = 8091889426, arrivals 198/225. -/
theorem cell12_arrivals :
    iter 198 8091889426 = 1 ∧ iter 225 72827004833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8091889426 ↔ P 72827004833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8091889426 ≠ iter k 72827004833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1714: u = 3235 + 1714*16384 = 28085411, B = 16177196818, arrivals 226/126. -/
theorem cell13_arrivals :
    iter 226 16177196818 = 1 ∧ iter 126 145594771361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16177196818 ↔ P 145594771361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 225, value 2. -/
theorem cell13_meet : iter 225 16177196818 = iter 225 145594771361 := by
  decide +kernel
/-- Cell 14 at j = 1714: u = 11427 + 1714*32768 = 56175779, B = 32357248786, arrivals 238/165. -/
theorem cell14_arrivals :
    iter 238 32357248786 = 1 ∧ iter 165 291215239073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32357248786 ↔ P 291215239073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32357248786 ≠ iter k 291215239073 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1714: u = 27811 + 1714*131072 = 224685219, B = 129418686226, arrivals 129/145. -/
theorem cell16_arrivals :
    iter 129 129418686226 = 1 ∧ iter 145 1164768176033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129418686226 ↔ P 1164768176033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 144, value 2. -/
theorem cell16_meet : iter 144 129418686226 = iter 144 1164768176033 := by
  decide +kernel
/-- Cell 17 at j = 1714: u = 224419 + 1714*262144 = 449539235, B = 258934599442, arrivals 203/230. -/
theorem cell17_arrivals :
    iter 203 258934599442 = 1 ∧ iter 230 2330411394977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258934599442 ↔ P 2330411394977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 258934599442 ≠ iter k 2330411394977 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1714: u = 93347 + 1714*524288 = 898722979, B = 517664435986, arrivals 204/204. -/
theorem cell18_arrivals :
    iter 204 517664435986 = 1 ∧ iter 204 4658979923873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517664435986 ↔ P 4658979923873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 108, value 92765. -/
theorem cell18_meet : iter 108 517664435986 = iter 108 4658979923873 := by
  decide +kernel
/-- Cell 28 at j = 1714: u = 409824419 + 1714*452984832 = 776825826467, B = 447451676045074, arrivals 247/228. -/
theorem cell28_arrivals :
    iter 247 447451676045074 = 1 ∧ iter 228 4027065084405665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447451676045074 ↔ P 4027065084405665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 447451676045074 ≠ iter k 4027065084405665 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1714: [0, 2, 7, 9, 11, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1974610 ≠ iter k 17771489 ∧
    iter k 7902226 ≠ iter k 71120033 ∧
    iter k 252759826 ≠ iter k 2274838433 ∧
    iter k 1011347218 ≠ iter k 9102124961 ∧
    iter k 4044517138 ≠ iter k 36400654241 ∧
    iter k 8091889426 ≠ iter k 72827004833 ∧
    iter k 32357248786 ≠ iter k 291215239073 ∧
    iter k 258934599442 ≠ iter k 2330411394977 ∧
    iter k 447451676045074 ≠ iter k 4027065084405665 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1714

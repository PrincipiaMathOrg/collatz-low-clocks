set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3039.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3039, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3039 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3039.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3039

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










/-- Cell 0 at j = 3039: u = 0 + 3039*2 = 6078, B = 3501010, arrivals 117/171. -/
theorem cell0_arrivals :
    iter 117 3501010 = 1 ∧ iter 171 31509089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3501010 ↔ P 31509089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3501010 = iter 170 31509089 := by
  decide +kernel
/-- Cell 1 at j = 3039: u = 1 + 3039*4 = 12157, B = 7002514, arrivals 126/126. -/
theorem cell1_arrivals :
    iter 126 7002514 = 1 ∧ iter 126 63022625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7002514 ↔ P 63022625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 13160. -/
theorem cell1_meet : iter 36 7002514 = iter 36 63022625 := by
  decide +kernel
/-- Cell 2 at j = 3039: u = 7 + 3039*8 = 24319, B = 14007826, arrivals 135/108. -/
theorem cell2_arrivals :
    iter 135 14007826 = 1 ∧ iter 108 126070433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14007826 ↔ P 126070433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14007826 ≠ iter k 126070433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3039: u = 11 + 3039*16 = 48635, B = 28013842, arrivals 90/136. -/
theorem cell3_arrivals :
    iter 90 28013842 = 1 ∧ iter 136 252124577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28013842 ↔ P 252124577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 28013842 = iter 135 252124577 := by
  decide +kernel
/-- Cell 4 at j = 3039: u = 19 + 3039*32 = 97267, B = 56025874, arrivals 91/137. -/
theorem cell4_arrivals :
    iter 91 56025874 = 1 ∧ iter 137 504232865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56025874 ↔ P 504232865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 56025874 = iter 136 504232865 := by
  decide +kernel
/-- Cell 5 at j = 3039: u = 3 + 3039*64 = 194499, B = 112031506, arrivals 111/84. -/
theorem cell5_arrivals :
    iter 111 112031506 = 1 ∧ iter 84 1008283553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112031506 ↔ P 1008283553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112031506 ≠ iter k 1008283553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3039: u = 99 + 3039*128 = 389091, B = 224116498, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 224116498 = 1 ∧ iter 177 2017048481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224116498 ↔ P 2017048481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 4732796. -/
theorem cell6_meet : iter 23 224116498 = iter 23 2017048481 := by
  decide +kernel
/-- Cell 7 at j = 3039: u = 35 + 3039*256 = 778019, B = 448139026, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 448139026 = 1 ∧ iter 124 4033251233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448139026 ↔ P 4033251233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 100945136. -/
theorem cell7_meet : iter 18 448139026 = iter 18 4033251233 := by
  decide +kernel
/-- Cell 8 at j = 3039: u = 419 + 3039*512 = 1556387, B = 896478994, arrivals 95/141. -/
theorem cell8_arrivals :
    iter 95 896478994 = 1 ∧ iter 141 8068310945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896478994 ↔ P 8068310945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 896478994 = iter 140 8068310945 := by
  decide +kernel
/-- Cell 9 at j = 3039: u = 675 + 3039*1024 = 3112611, B = 1792864018, arrivals 180/172. -/
theorem cell9_arrivals :
    iter 180 1792864018 = 1 ∧ iter 172 16135776161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1792864018 ↔ P 16135776161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1792864018 = iter 179 16135776161 := by
  decide +kernel
/-- Cell 10 at j = 3039: u = 163 + 3039*2048 = 6224035, B = 3585044242, arrivals 111/200. -/
theorem cell10_arrivals :
    iter 111 3585044242 = 1 ∧ iter 200 32265398177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3585044242 ↔ P 32265398177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3585044242 ≠ iter k 32265398177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3039: u = 1187 + 3039*4096 = 12448931, B = 7170584338, arrivals 136/212. -/
theorem cell11_arrivals :
    iter 136 7170584338 = 1 ∧ iter 212 64535259041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7170584338 ↔ P 64535259041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 7170584338 = iter 211 64535259041 := by
  decide +kernel
/-- Cell 12 at j = 3039: u = 7331 + 3039*8192 = 24902819, B = 14344023826, arrivals 183/145. -/
theorem cell12_arrivals :
    iter 183 14344023826 = 1 ∧ iter 145 129096214433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14344023826 ↔ P 129096214433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 14344023826 = iter 182 129096214433 := by
  decide +kernel
/-- Cell 13 at j = 3039: u = 3235 + 3039*16384 = 49794211, B = 28681465618, arrivals 130/214. -/
theorem cell13_arrivals :
    iter 130 28681465618 = 1 ∧ iter 214 258133190561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28681465618 ↔ P 258133190561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 28681465618 = iter 213 258133190561 := by
  decide +kernel
/-- Cell 14 at j = 3039: u = 11427 + 3039*32768 = 99593379, B = 57365786386, arrivals 204/204. -/
theorem cell14_arrivals :
    iter 204 57365786386 = 1 ∧ iter 204 516292077473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57365786386 ↔ P 516292077473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 116, value 9758. -/
theorem cell14_meet : iter 116 57365786386 = iter 116 516292077473 := by
  decide +kernel
/-- Cell 16 at j = 3039: u = 27811 + 3039*131072 = 398355619, B = 229452836626, arrivals 95/133. -/
theorem cell16_arrivals :
    iter 95 229452836626 = 1 ∧ iter 133 2065075529633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229452836626 ↔ P 2065075529633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 132, value 2. -/
theorem cell16_meet : iter 132 229452836626 = iter 132 2065075529633 := by
  decide +kernel
/-- Cell 17 at j = 3039: u = 224419 + 3039*262144 = 796880035, B = 459002900242, arrivals 180/218. -/
theorem cell17_arrivals :
    iter 180 459002900242 = 1 ∧ iter 218 4131026102177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459002900242 ↔ P 4131026102177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 459002900242 = iter 217 4131026102177 := by
  decide +kernel
/-- Cell 18 at j = 3039: u = 93347 + 3039*524288 = 1593404579, B = 917801037586, arrivals 189/208. -/
theorem cell18_arrivals :
    iter 189 917801037586 = 1 ∧ iter 208 8260209338273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917801037586 ↔ P 8260209338273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 917801037586 ≠ iter k 8260209338273 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3039: u = 409824419 + 3039*452984832 = 1377030728867, B = 793169699827474, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 793169699827474 = 1 ∧ iter 232 7138527298447265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793169699827474 ↔ P 7138527298447265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 75, value 350137883. -/
theorem cell28_meet : iter 75 793169699827474 = iter 75 7138527298447265 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3039: [2, 5, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14007826 ≠ iter k 126070433 ∧
    iter k 112031506 ≠ iter k 1008283553 ∧
    iter k 3585044242 ≠ iter k 32265398177 ∧
    iter k 917801037586 ≠ iter k 8260209338273 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3039

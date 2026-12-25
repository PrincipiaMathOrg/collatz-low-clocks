set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2085.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2085, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2085 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2085.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2085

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










/-- Cell 0 at j = 2085: u = 0 + 2085*2 = 4170, B = 2402002, arrivals 64/96. -/
theorem cell0_arrivals :
    iter 64 2402002 = 1 ∧ iter 96 21618017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2402002 ↔ P 21618017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 2402002 = iter 95 21618017 := by
  decide +kernel
/-- Cell 1 at j = 2085: u = 1 + 2085*4 = 8341, B = 4804498, arrivals 154/149. -/
theorem cell1_arrivals :
    iter 154 4804498 = 1 ∧ iter 149 43240481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4804498 ↔ P 43240481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4804498 ≠ iter k 43240481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2085: u = 7 + 2085*8 = 16687, B = 9611794, arrivals 82/136. -/
theorem cell2_arrivals :
    iter 82 9611794 = 1 ∧ iter 136 86506145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9611794 ↔ P 86506145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 9611794 = iter 135 86506145 := by
  decide +kernel
/-- Cell 3 at j = 2085: u = 11 + 2085*16 = 33371, B = 19221778, arrivals 167/67. -/
theorem cell3_arrivals :
    iter 167 19221778 = 1 ∧ iter 67 172996001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19221778 ↔ P 172996001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 166, value 2. -/
theorem cell3_meet : iter 166 19221778 = iter 166 172996001 := by
  decide +kernel
/-- Cell 4 at j = 2085: u = 19 + 2085*32 = 66739, B = 38441746, arrivals 157/157. -/
theorem cell4_arrivals :
    iter 157 38441746 = 1 ∧ iter 157 345975713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38441746 ↔ P 345975713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 91, value 47. -/
theorem cell4_meet : iter 91 38441746 = iter 91 345975713 := by
  decide +kernel
/-- Cell 5 at j = 2085: u = 3 + 2085*64 = 133443, B = 76863250, arrivals 177/158. -/
theorem cell5_arrivals :
    iter 177 76863250 = 1 ∧ iter 158 691769249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76863250 ↔ P 691769249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76863250 ≠ iter k 691769249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2085: u = 99 + 2085*128 = 266979, B = 153779986, arrivals 154/154. -/
theorem cell6_arrivals :
    iter 154 153779986 = 1 ∧ iter 154 1384019873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153779986 ↔ P 1384019873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 43840703. -/
theorem cell6_meet : iter 24 153779986 = iter 24 1384019873 := by
  decide +kernel
/-- Cell 7 at j = 2085: u = 35 + 2085*256 = 533795, B = 307466002, arrivals 122/141. -/
theorem cell7_arrivals :
    iter 122 307466002 = 1 ∧ iter 141 2767194017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307466002 ↔ P 2767194017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 307466002 ≠ iter k 2767194017 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2085: u = 419 + 2085*512 = 1067939, B = 615132946, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 615132946 = 1 ∧ iter 161 5536196513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615132946 ↔ P 5536196513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 95, value 47. -/
theorem cell8_meet : iter 95 615132946 = iter 95 5536196513 := by
  decide +kernel
/-- Cell 9 at j = 2085: u = 675 + 2085*1024 = 2135715, B = 1230171922, arrivals 73/105. -/
theorem cell9_arrivals :
    iter 73 1230171922 = 1 ∧ iter 105 11071547297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1230171922 ↔ P 11071547297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 104, value 2. -/
theorem cell9_meet : iter 104 1230171922 = iter 104 11071547297 := by
  decide +kernel
/-- Cell 10 at j = 2085: u = 163 + 2085*2048 = 4270243, B = 2459660050, arrivals 182/182. -/
theorem cell10_arrivals :
    iter 182 2459660050 = 1 ∧ iter 182 22136940449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2459660050 ↔ P 22136940449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 116, value 47. -/
theorem cell10_meet : iter 116 2459660050 = iter 116 22136940449 := by
  decide +kernel
/-- Cell 11 at j = 2085: u = 1187 + 2085*4096 = 8541347, B = 4919815954, arrivals 164/175. -/
theorem cell11_arrivals :
    iter 164 4919815954 = 1 ∧ iter 175 44278343585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4919815954 ↔ P 44278343585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4919815954 ≠ iter k 44278343585 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2085: u = 7331 + 2085*8192 = 17087651, B = 9842487058, arrivals 257/333. -/
theorem cell12_arrivals :
    iter 257 9842487058 = 1 ∧ iter 333 88582383521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9842487058 ↔ P 88582383521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 332, value 2. -/
theorem cell12_meet : iter 332 9842487058 = iter 332 88582383521 := by
  decide +kernel
/-- Cell 13 at j = 2085: u = 3235 + 2085*16384 = 34163875, B = 19678392082, arrivals 161/147. -/
theorem cell13_arrivals :
    iter 161 19678392082 = 1 ∧ iter 147 177105528737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19678392082 ↔ P 177105528737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 160, value 2. -/
theorem cell13_meet : iter 160 19678392082 = iter 160 177105528737 := by
  decide +kernel
/-- Cell 14 at j = 2085: u = 11427 + 2085*32768 = 68332707, B = 39359639314, arrivals 162/162. -/
theorem cell14_arrivals :
    iter 162 39359639314 = 1 ∧ iter 162 354236753825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39359639314 ↔ P 354236753825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 105, value 56423. -/
theorem cell14_meet : iter 105 39359639314 = iter 105 354236753825 := by
  decide +kernel
/-- Cell 16 at j = 2085: u = 27811 + 2085*131072 = 273312931, B = 157428248338, arrivals 112/112. -/
theorem cell16_arrivals :
    iter 112 157428248338 = 1 ∧ iter 112 1416854235041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157428248338 ↔ P 1416854235041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 5200400. -/
theorem cell16_meet : iter 45 157428248338 = iter 45 1416854235041 := by
  decide +kernel
/-- Cell 17 at j = 2085: u = 224419 + 2085*262144 = 546794659, B = 314953723666, arrivals 170/165. -/
theorem cell17_arrivals :
    iter 170 314953723666 = 1 ∧ iter 165 2834583512993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314953723666 ↔ P 2834583512993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 314953723666 ≠ iter k 2834583512993 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2085: u = 93347 + 2085*524288 = 1093233827, B = 629702684434, arrivals 166/274. -/
theorem cell18_arrivals :
    iter 166 629702684434 = 1 ∧ iter 274 5667324159905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629702684434 ↔ P 5667324159905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 273, value 2. -/
theorem cell18_meet : iter 273 629702684434 = iter 273 5667324159905 := by
  decide +kernel
/-- Cell 28 at j = 2085: u = 409824419 + 2085*452984832 = 944883199139, B = 544252722704146, arrivals 203/344. -/
theorem cell28_arrivals :
    iter 203 544252722704146 = 1 ∧ iter 344 4898274504337313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544252722704146 ↔ P 4898274504337313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 544252722704146 ≠ iter k 4898274504337313 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2085: [1, 5, 7, 11, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4804498 ≠ iter k 43240481 ∧
    iter k 76863250 ≠ iter k 691769249 ∧
    iter k 307466002 ≠ iter k 2767194017 ∧
    iter k 4919815954 ≠ iter k 44278343585 ∧
    iter k 314953723666 ≠ iter k 2834583512993 ∧
    iter k 544252722704146 ≠ iter k 4898274504337313 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2085

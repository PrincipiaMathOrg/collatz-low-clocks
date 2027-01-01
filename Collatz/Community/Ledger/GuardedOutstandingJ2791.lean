set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2791.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2791, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2791 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2791.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2791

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










/-- Cell 0 at j = 2791: u = 0 + 2791*2 = 5582, B = 3215314, arrivals 98/117. -/
theorem cell0_arrivals :
    iter 98 3215314 = 1 ∧ iter 117 28937825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3215314 ↔ P 28937825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3215314 ≠ iter k 28937825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2791: u = 1 + 2791*4 = 11165, B = 6431122, arrivals 53/83. -/
theorem cell1_arrivals :
    iter 53 6431122 = 1 ∧ iter 83 57880097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6431122 ↔ P 57880097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 82, value 2. -/
theorem cell1_meet : iter 82 6431122 = iter 82 57880097 := by
  decide +kernel
/-- Cell 2 at j = 2791: u = 7 + 2791*8 = 22335, B = 12865042, arrivals 54/176. -/
theorem cell2_arrivals :
    iter 54 12865042 = 1 ∧ iter 176 115785377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12865042 ↔ P 115785377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 12865042 = iter 175 115785377 := by
  decide +kernel
/-- Cell 3 at j = 2791: u = 11 + 2791*16 = 44667, B = 25728274, arrivals 74/177. -/
theorem cell3_arrivals :
    iter 74 25728274 = 1 ∧ iter 177 231554465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25728274 ↔ P 231554465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25728274 ≠ iter k 231554465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2791: u = 19 + 2791*32 = 89331, B = 51454738, arrivals 102/167. -/
theorem cell4_arrivals :
    iter 102 51454738 = 1 ∧ iter 167 463092641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51454738 ↔ P 463092641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51454738 ≠ iter k 463092641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2791: u = 3 + 2791*64 = 178627, B = 102889234, arrivals 122/152. -/
theorem cell5_arrivals :
    iter 122 102889234 = 1 ∧ iter 152 926003105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102889234 ↔ P 926003105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 102889234 = iter 151 926003105 := by
  decide +kernel
/-- Cell 6 at j = 2791: u = 99 + 2791*128 = 357347, B = 205831954, arrivals 142/180. -/
theorem cell6_arrivals :
    iter 142 205831954 = 1 ∧ iter 180 1852487585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205831954 ↔ P 1852487585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 205831954 = iter 179 1852487585 := by
  decide +kernel
/-- Cell 7 at j = 2791: u = 35 + 2791*256 = 714531, B = 411569938, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 411569938 = 1 ∧ iter 143 3704129441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411569938 ↔ P 3704129441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 64, value 124031. -/
theorem cell7_meet : iter 64 411569938 = iter 64 3704129441 := by
  decide +kernel
/-- Cell 8 at j = 2791: u = 419 + 2791*512 = 1429411, B = 823340818, arrivals 182/98. -/
theorem cell8_arrivals :
    iter 182 823340818 = 1 ∧ iter 98 7410067361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823340818 ↔ P 7410067361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 181, value 2. -/
theorem cell8_meet : iter 181 823340818 = iter 181 7410067361 := by
  decide +kernel
/-- Cell 9 at j = 2791: u = 675 + 2791*1024 = 2858659, B = 1646587666, arrivals 107/164. -/
theorem cell9_arrivals :
    iter 107 1646587666 = 1 ∧ iter 164 14819288993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1646587666 ↔ P 14819288993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1646587666 ≠ iter k 14819288993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2791: u = 163 + 2791*2048 = 5716131, B = 3292491538, arrivals 192/176. -/
theorem cell10_arrivals :
    iter 192 3292491538 = 1 ∧ iter 176 29632423841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3292491538 ↔ P 29632423841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 3292491538 = iter 191 29632423841 := by
  decide +kernel
/-- Cell 11 at j = 2791: u = 1187 + 2791*4096 = 11433123, B = 6585478930, arrivals 109/185. -/
theorem cell11_arrivals :
    iter 109 6585478930 = 1 ∧ iter 185 59269310369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6585478930 ↔ P 59269310369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 184, value 2. -/
theorem cell11_meet : iter 184 6585478930 = iter 184 59269310369 := by
  decide +kernel
/-- Cell 12 at j = 2791: u = 7331 + 2791*8192 = 22871203, B = 13173813010, arrivals 194/175. -/
theorem cell12_arrivals :
    iter 194 13173813010 = 1 ∧ iter 175 118564317089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13173813010 ↔ P 118564317089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13173813010 ≠ iter k 118564317089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2791: u = 3235 + 2791*16384 = 45730979, B = 26341043986, arrivals 160/168. -/
theorem cell13_arrivals :
    iter 160 26341043986 = 1 ∧ iter 168 237069395873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26341043986 ↔ P 237069395873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 26341043986 = iter 167 237069395873 := by
  decide +kernel
/-- Cell 14 at j = 2791: u = 11427 + 2791*32768 = 91466915, B = 52684943122, arrivals 150/150. -/
theorem cell14_arrivals :
    iter 150 52684943122 = 1 ∧ iter 150 474164488097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52684943122 ↔ P 474164488097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 99, value 19892. -/
theorem cell14_meet : iter 99 52684943122 = iter 99 474164488097 := by
  decide +kernel
/-- Cell 16 at j = 2791: u = 27811 + 2791*131072 = 365849763, B = 210729463570, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 210729463570 = 1 ∧ iter 114 1896565172129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210729463570 ↔ P 1896565172129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 87113. -/
theorem cell16_meet : iter 64 210729463570 = iter 64 1896565172129 := by
  decide +kernel
/-- Cell 17 at j = 2791: u = 224419 + 2791*262144 = 731868323, B = 421556154130, arrivals 134/191. -/
theorem cell17_arrivals :
    iter 134 421556154130 = 1 ∧ iter 191 3794005387169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421556154130 ↔ P 3794005387169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 421556154130 ≠ iter k 3794005387169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2791: u = 93347 + 2791*524288 = 1463381155, B = 842907545362, arrivals 238/238. -/
theorem cell18_arrivals :
    iter 238 842907545362 = 1 ∧ iter 238 7586167908257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842907545362 ↔ P 7586167908257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 523766. -/
theorem cell18_meet : iter 149 842907545362 = iter 149 7586167908257 := by
  decide +kernel
/-- Cell 28 at j = 2791: u = 409824419 + 2791*452984832 = 1264690490531, B = 728461722545938, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 728461722545938 = 1 ∧ iter 205 6556155502913441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728461722545938 ↔ P 6556155502913441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 64169625323. -/
theorem cell28_meet : iter 42 728461722545938 = iter 42 6556155502913441 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2791: [0, 3, 4, 9, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3215314 ≠ iter k 28937825 ∧
    iter k 25728274 ≠ iter k 231554465 ∧
    iter k 51454738 ≠ iter k 463092641 ∧
    iter k 1646587666 ≠ iter k 14819288993 ∧
    iter k 13173813010 ≠ iter k 118564317089 ∧
    iter k 421556154130 ≠ iter k 3794005387169 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2791

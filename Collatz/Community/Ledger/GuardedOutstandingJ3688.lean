set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3688.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3688, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3688 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3688.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3688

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










/-- Cell 0 at j = 3688: u = 0 + 3688*2 = 7376, B = 4248658, arrivals 157/157. -/
theorem cell0_arrivals :
    iter 157 4248658 = 1 ∧ iter 157 38237921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4248658 ↔ P 38237921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 35930. -/
theorem cell0_meet : iter 37 4248658 = iter 37 38237921 := by
  decide +kernel
/-- Cell 1 at j = 3688: u = 1 + 3688*4 = 14753, B = 8497810, arrivals 85/131. -/
theorem cell1_arrivals :
    iter 85 8497810 = 1 ∧ iter 131 76480289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8497810 ↔ P 76480289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8497810 = iter 130 76480289 := by
  decide +kernel
/-- Cell 2 at j = 3688: u = 7 + 3688*8 = 29511, B = 16998418, arrivals 178/159. -/
theorem cell2_arrivals :
    iter 178 16998418 = 1 ∧ iter 159 152985761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16998418 ↔ P 152985761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16998418 ≠ iter k 152985761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3688: u = 11 + 3688*16 = 59019, B = 33995026, arrivals 103/160. -/
theorem cell3_arrivals :
    iter 103 33995026 = 1 ∧ iter 160 305955233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33995026 ↔ P 305955233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33995026 ≠ iter k 305955233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3688: u = 19 + 3688*32 = 118035, B = 67988242, arrivals 77/134. -/
theorem cell4_arrivals :
    iter 77 67988242 = 1 ∧ iter 134 611894177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67988242 ↔ P 611894177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67988242 ≠ iter k 611894177 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3688: u = 3 + 3688*64 = 236035, B = 135956242, arrivals 105/246. -/
theorem cell5_arrivals :
    iter 105 135956242 = 1 ∧ iter 246 1223606177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135956242 ↔ P 1223606177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 135956242 ≠ iter k 1223606177 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3688: u = 99 + 3688*128 = 472163, B = 271965970, arrivals 79/144. -/
theorem cell6_arrivals :
    iter 79 271965970 = 1 ∧ iter 144 2447693729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271965970 ↔ P 2447693729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 271965970 ≠ iter k 2447693729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3688: u = 35 + 3688*256 = 944163, B = 543837970, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 543837970 = 1 ∧ iter 164 4894541729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543837970 ↔ P 4894541729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54445205. -/
theorem cell7_meet : iter 16 543837970 = iter 16 4894541729 := by
  decide +kernel
/-- Cell 8 at j = 3688: u = 419 + 3688*512 = 1888675, B = 1087876882, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1087876882 = 1 ∧ iter 184 9790891937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087876882 ↔ P 9790891937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 81682895. -/
theorem cell8_meet : iter 18 1087876882 = iter 18 9790891937 := by
  decide +kernel
/-- Cell 9 at j = 3688: u = 675 + 3688*1024 = 3777187, B = 2175659794, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 2175659794 = 1 ∧ iter 166 19580938145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2175659794 ↔ P 19580938145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 242561. -/
theorem cell9_meet : iter 48 2175659794 = iter 48 19580938145 := by
  decide +kernel
/-- Cell 10 at j = 3688: u = 163 + 3688*2048 = 7553187, B = 4350635794, arrivals 167/121. -/
theorem cell10_arrivals :
    iter 167 4350635794 = 1 ∧ iter 121 39155722145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4350635794 ↔ P 39155722145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4350635794 = iter 166 39155722145 := by
  decide +kernel
/-- Cell 11 at j = 3688: u = 1187 + 3688*4096 = 15107235, B = 8701767442, arrivals 141/103. -/
theorem cell11_arrivals :
    iter 141 8701767442 = 1 ∧ iter 103 78315906977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8701767442 ↔ P 78315906977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 8701767442 = iter 140 78315906977 := by
  decide +kernel
/-- Cell 12 at j = 3688: u = 7331 + 3688*8192 = 30219427, B = 17406390034, arrivals 112/188. -/
theorem cell12_arrivals :
    iter 112 17406390034 = 1 ∧ iter 188 156657510305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17406390034 ↔ P 156657510305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 17406390034 = iter 187 156657510305 := by
  decide +kernel
/-- Cell 13 at j = 3688: u = 3235 + 3688*16384 = 60427427, B = 34806198034, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 34806198034 = 1 ∧ iter 181 313255782305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34806198034 ↔ P 313255782305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 123, value 11240. -/
theorem cell13_meet : iter 123 34806198034 = iter 123 313255782305 := by
  decide +kernel
/-- Cell 14 at j = 3688: u = 11427 + 3688*32768 = 120859811, B = 69615251218, arrivals 236/152. -/
theorem cell14_arrivals :
    iter 236 69615251218 = 1 ∧ iter 152 626537260961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69615251218 ↔ P 626537260961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 69615251218 = iter 235 626537260961 := by
  decide +kernel
/-- Cell 16 at j = 3688: u = 27811 + 3688*131072 = 483421347, B = 278450695954, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 278450695954 = 1 ∧ iter 184 2506056263585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278450695954 ↔ P 2506056263585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 126, value 11240. -/
theorem cell16_meet : iter 126 278450695954 = iter 126 2506056263585 := by
  decide +kernel
/-- Cell 17 at j = 3688: u = 224419 + 3688*262144 = 967011491, B = 556998618898, arrivals 193/174. -/
theorem cell17_arrivals :
    iter 193 556998618898 = 1 ∧ iter 174 5012987570081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556998618898 ↔ P 5012987570081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 556998618898 ≠ iter k 5012987570081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3688: u = 93347 + 3688*524288 = 1933667491, B = 1113792474898, arrivals 186/186. -/
theorem cell18_arrivals :
    iter 186 1113792474898 = 1 ∧ iter 186 10024132274081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1113792474898 ↔ P 10024132274081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 36, value 232564412. -/
theorem cell18_meet : iter 36 1113792474898 = iter 36 10024132274081 := by
  decide +kernel
/-- Cell 28 at j = 3688: u = 409824419 + 3688*452984832 = 1671017884835, B = 962506301665042, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 962506301665042 = 1 ∧ iter 191 8662556714985377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962506301665042 ↔ P 8662556714985377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 82, value 7259644946. -/
theorem cell28_meet : iter 82 962506301665042 = iter 82 8662556714985377 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3688: [2, 3, 4, 5, 6, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16998418 ≠ iter k 152985761 ∧
    iter k 33995026 ≠ iter k 305955233 ∧
    iter k 67988242 ≠ iter k 611894177 ∧
    iter k 135956242 ≠ iter k 1223606177 ∧
    iter k 271965970 ≠ iter k 2447693729 ∧
    iter k 556998618898 ≠ iter k 5012987570081 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3688

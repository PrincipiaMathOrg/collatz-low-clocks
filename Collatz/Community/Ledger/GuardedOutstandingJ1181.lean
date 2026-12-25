set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1181.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1181, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1181 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1181.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1181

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










/-- Cell 0 at j = 1181: u = 0 + 1181*2 = 2362, B = 1360594, arrivals 122/130. -/
theorem cell0_arrivals :
    iter 122 1360594 = 1 ∧ iter 130 12245345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1360594 ↔ P 12245345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 1360594 = iter 129 12245345 := by
  decide +kernel
/-- Cell 1 at j = 1181: u = 1 + 1181*4 = 4725, B = 2721682, arrivals 123/112. -/
theorem cell1_arrivals :
    iter 123 2721682 = 1 ∧ iter 112 24495137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2721682 ↔ P 24495137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2721682 ≠ iter k 24495137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1181: u = 7 + 1181*8 = 9455, B = 5446162, arrivals 189/113. -/
theorem cell2_arrivals :
    iter 189 5446162 = 1 ∧ iter 113 49015457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5446162 ↔ P 49015457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 5446162 = iter 188 49015457 := by
  decide +kernel
/-- Cell 3 at j = 1181: u = 11 + 1181*16 = 18907, B = 10890514, arrivals 114/133. -/
theorem cell3_arrivals :
    iter 114 10890514 = 1 ∧ iter 133 98014625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10890514 ↔ P 98014625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10890514 ≠ iter k 98014625 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1181: u = 19 + 1181*32 = 37811, B = 21779218, arrivals 88/80. -/
theorem cell4_arrivals :
    iter 88 21779218 = 1 ∧ iter 80 196012961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21779218 ↔ P 196012961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 87, value 2. -/
theorem cell4_meet : iter 87 21779218 = iter 87 196012961 := by
  decide +kernel
/-- Cell 5 at j = 1181: u = 3 + 1181*64 = 75587, B = 43538194, arrivals 238/154. -/
theorem cell5_arrivals :
    iter 238 43538194 = 1 ∧ iter 154 391843745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43538194 ↔ P 391843745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 237, value 2. -/
theorem cell5_meet : iter 237 43538194 = iter 237 391843745 := by
  decide +kernel
/-- Cell 6 at j = 1181: u = 99 + 1181*128 = 151267, B = 87129874, arrivals 220/220. -/
theorem cell6_arrivals :
    iter 220 87129874 = 1 ∧ iter 220 784168865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87129874 ↔ P 784168865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 6209903. -/
theorem cell6_meet : iter 26 87129874 = iter 26 784168865 := by
  decide +kernel
/-- Cell 7 at j = 1181: u = 35 + 1181*256 = 302371, B = 174165778, arrivals 137/129. -/
theorem cell7_arrivals :
    iter 137 174165778 = 1 ∧ iter 129 1567492001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174165778 ↔ P 1567492001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 174165778 = iter 136 1567492001 := by
  decide +kernel
/-- Cell 8 at j = 1181: u = 419 + 1181*512 = 605091, B = 348532498, arrivals 222/222. -/
theorem cell8_arrivals :
    iter 222 348532498 = 1 ∧ iter 222 3136792481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348532498 ↔ P 3136792481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 52, value 196715. -/
theorem cell8_meet : iter 52 348532498 = iter 52 3136792481 := by
  decide +kernel
/-- Cell 9 at j = 1181: u = 675 + 1181*1024 = 1210019, B = 696971026, arrivals 120/85. -/
theorem cell9_arrivals :
    iter 120 696971026 = 1 ∧ iter 85 6272739233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696971026 ↔ P 6272739233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 696971026 ≠ iter k 6272739233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1181: u = 163 + 1181*2048 = 2418851, B = 1393258258, arrivals 70/159. -/
theorem cell10_arrivals :
    iter 70 1393258258 = 1 ∧ iter 159 12539324321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1393258258 ↔ P 12539324321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1393258258 ≠ iter k 12539324321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1181: u = 1187 + 1181*4096 = 4838563, B = 2787012370, arrivals 141/160. -/
theorem cell11_arrivals :
    iter 141 2787012370 = 1 ∧ iter 160 25083111329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2787012370 ↔ P 25083111329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2787012370 ≠ iter k 25083111329 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1181: u = 7331 + 1181*8192 = 9682083, B = 5576879890, arrivals 96/245. -/
theorem cell12_arrivals :
    iter 96 5576879890 = 1 ∧ iter 245 50191919009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5576879890 ↔ P 50191919009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5576879890 ≠ iter k 50191919009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1181: u = 3235 + 1181*16384 = 19352739, B = 11147177746, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 11147177746 = 1 ∧ iter 124 100324599713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11147177746 ↔ P 100324599713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 114, value 11. -/
theorem cell13_meet : iter 114 11147177746 = iter 114 100324599713 := by
  decide +kernel
/-- Cell 14 at j = 1181: u = 11427 + 1181*32768 = 38710435, B = 22297210642, arrivals 201/163. -/
theorem cell14_arrivals :
    iter 201 22297210642 = 1 ∧ iter 163 200674895777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22297210642 ↔ P 200674895777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 22297210642 = iter 200 200674895777 := by
  decide +kernel
/-- Cell 16 at j = 1181: u = 27811 + 1181*131072 = 154823843, B = 89178533650, arrivals 203/127. -/
theorem cell16_arrivals :
    iter 203 89178533650 = 1 ∧ iter 127 802606802849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89178533650 ↔ P 802606802849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 2. -/
theorem cell16_meet : iter 202 89178533650 = iter 202 802606802849 := by
  decide +kernel
/-- Cell 17 at j = 1181: u = 224419 + 1181*262144 = 309816483, B = 178454294290, arrivals 166/231. -/
theorem cell17_arrivals :
    iter 166 178454294290 = 1 ∧ iter 231 1606088648609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178454294290 ↔ P 1606088648609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 178454294290 ≠ iter k 1606088648609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1181: u = 93347 + 1181*524288 = 619277475, B = 356703825682, arrivals 251/148. -/
theorem cell18_arrivals :
    iter 251 356703825682 = 1 ∧ iter 148 3210334431137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356703825682 ↔ P 3210334431137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 356703825682 ≠ iter k 3210334431137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1181: u = 409824419 + 1181*452984832 = 535384911011, B = 308381708742418, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 308381708742418 = 1 ∧ iter 210 2775435378681761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308381708742418 ↔ P 2775435378681761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 74, value 7351151213. -/
theorem cell28_meet : iter 74 308381708742418 = iter 74 2775435378681761 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1181: [1, 3, 9, 10, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2721682 ≠ iter k 24495137 ∧
    iter k 10890514 ≠ iter k 98014625 ∧
    iter k 696971026 ≠ iter k 6272739233 ∧
    iter k 1393258258 ≠ iter k 12539324321 ∧
    iter k 2787012370 ≠ iter k 25083111329 ∧
    iter k 5576879890 ≠ iter k 50191919009 ∧
    iter k 178454294290 ≠ iter k 1606088648609 ∧
    iter k 356703825682 ≠ iter k 3210334431137 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1181

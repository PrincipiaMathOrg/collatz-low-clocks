set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1366.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1366, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1366 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1366.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1366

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










/-- Cell 0 at j = 1366: u = 0 + 1366*2 = 2732, B = 1573714, arrivals 146/89. -/
theorem cell0_arrivals :
    iter 146 1573714 = 1 ∧ iter 89 14163425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1573714 ↔ P 14163425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1573714 ≠ iter k 14163425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1366: u = 1 + 1366*4 = 5465, B = 3147922, arrivals 71/55. -/
theorem cell1_arrivals :
    iter 71 3147922 = 1 ∧ iter 55 28331297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3147922 ↔ P 28331297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 70, value 2. -/
theorem cell1_meet : iter 70 3147922 = iter 70 28331297 := by
  decide +kernel
/-- Cell 2 at j = 1366: u = 7 + 1366*8 = 10935, B = 6298642, arrivals 156/148. -/
theorem cell2_arrivals :
    iter 156 6298642 = 1 ∧ iter 148 56687777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6298642 ↔ P 56687777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 6298642 = iter 155 56687777 := by
  decide +kernel
/-- Cell 3 at j = 1366: u = 11 + 1366*16 = 21867, B = 12595474, arrivals 73/195. -/
theorem cell3_arrivals :
    iter 73 12595474 = 1 ∧ iter 195 113359265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12595474 ↔ P 113359265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 12595474 = iter 194 113359265 := by
  decide +kernel
/-- Cell 4 at j = 1366: u = 19 + 1366*32 = 43731, B = 25189138, arrivals 177/196. -/
theorem cell4_arrivals :
    iter 177 25189138 = 1 ∧ iter 196 226702241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25189138 ↔ P 226702241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25189138 ≠ iter k 226702241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1366: u = 3 + 1366*64 = 87427, B = 50358034, arrivals 113/113. -/
theorem cell5_arrivals :
    iter 113 50358034 = 1 ∧ iter 113 453222305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50358034 ↔ P 453222305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 12113246. -/
theorem cell5_meet : iter 29 50358034 = iter 29 453222305 := by
  decide +kernel
/-- Cell 6 at j = 1366: u = 99 + 1366*128 = 174947, B = 100769554, arrivals 179/247. -/
theorem cell6_arrivals :
    iter 179 100769554 = 1 ∧ iter 247 906925985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100769554 ↔ P 906925985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 246, value 2. -/
theorem cell6_meet : iter 246 100769554 = iter 246 906925985 := by
  decide +kernel
/-- Cell 7 at j = 1366: u = 35 + 1366*256 = 349731, B = 201445138, arrivals 180/96. -/
theorem cell7_arrivals :
    iter 180 201445138 = 1 ∧ iter 96 1813006241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201445138 ↔ P 1813006241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 201445138 = iter 179 1813006241 := by
  decide +kernel
/-- Cell 8 at j = 1366: u = 419 + 1366*512 = 699811, B = 403091218, arrivals 176/154. -/
theorem cell8_arrivals :
    iter 176 403091218 = 1 ∧ iter 154 3627820961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403091218 ↔ P 3627820961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 403091218 = iter 175 3627820961 := by
  decide +kernel
/-- Cell 9 at j = 1366: u = 675 + 1366*1024 = 1399459, B = 806088466, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 806088466 = 1 ∧ iter 117 7254796193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806088466 ↔ P 7254796193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 255917. -/
theorem cell9_meet : iter 56 806088466 = iter 56 7254796193 := by
  decide +kernel
/-- Cell 10 at j = 1366: u = 163 + 1366*2048 = 2797731, B = 1611493138, arrivals 99/278. -/
theorem cell10_arrivals :
    iter 99 1611493138 = 1 ∧ iter 278 14503438241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1611493138 ↔ P 14503438241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1611493138 ≠ iter k 14503438241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1366: u = 1187 + 1366*4096 = 5596323, B = 3223482130, arrivals 81/203. -/
theorem cell11_arrivals :
    iter 81 3223482130 = 1 ∧ iter 203 29011339169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3223482130 ↔ P 29011339169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 3223482130 = iter 202 29011339169 := by
  decide +kernel
/-- Cell 12 at j = 1366: u = 7331 + 1366*8192 = 11197603, B = 6449819410, arrivals 101/223. -/
theorem cell12_arrivals :
    iter 101 6449819410 = 1 ∧ iter 223 58048374689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6449819410 ↔ P 58048374689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 6449819410 = iter 222 58048374689 := by
  decide +kernel
/-- Cell 13 at j = 1366: u = 3235 + 1366*16384 = 22383779, B = 12893056786, arrivals 132/186. -/
theorem cell13_arrivals :
    iter 132 12893056786 = 1 ∧ iter 186 116037511073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12893056786 ↔ P 116037511073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 12893056786 = iter 185 116037511073 := by
  decide +kernel
/-- Cell 14 at j = 1366: u = 11427 + 1366*32768 = 44772515, B = 25788968722, arrivals 133/122. -/
theorem cell14_arrivals :
    iter 133 25788968722 = 1 ∧ iter 122 232100718497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25788968722 ↔ P 232100718497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25788968722 ≠ iter k 232100718497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1366: u = 27811 + 1366*131072 = 179072163, B = 103145565970, arrivals 162/124. -/
theorem cell16_arrivals :
    iter 162 103145565970 = 1 ∧ iter 124 928310093729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103145565970 ↔ P 928310093729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 103145565970 = iter 161 928310093729 := by
  decide +kernel
/-- Cell 17 at j = 1366: u = 224419 + 1366*262144 = 358313123, B = 206388358930, arrivals 209/190. -/
theorem cell17_arrivals :
    iter 209 206388358930 = 1 ∧ iter 190 1857495230369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206388358930 ↔ P 1857495230369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 206388358930 ≠ iter k 1857495230369 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1366: u = 93347 + 1366*524288 = 716270755, B = 412571954962, arrivals 210/164. -/
theorem cell18_arrivals :
    iter 210 412571954962 = 1 ∧ iter 164 3713147594657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412571954962 ↔ P 3713147594657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 412571954962 = iter 209 3713147594657 := by
  decide +kernel
/-- Cell 28 at j = 1366: u = 409824419 + 1366*452984832 = 619187104931, B = 356651772440338, arrivals 142/253. -/
theorem cell28_arrivals :
    iter 142 356651772440338 = 1 ∧ iter 253 3209865951963041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356651772440338 ↔ P 3209865951963041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 356651772440338 ≠ iter k 3209865951963041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1366: [0, 4, 10, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1573714 ≠ iter k 14163425 ∧
    iter k 25189138 ≠ iter k 226702241 ∧
    iter k 1611493138 ≠ iter k 14503438241 ∧
    iter k 25788968722 ≠ iter k 232100718497 ∧
    iter k 206388358930 ≠ iter k 1857495230369 ∧
    iter k 356651772440338 ≠ iter k 3209865951963041 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1366

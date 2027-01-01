set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1332.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1332, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1332 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1332.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1332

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










/-- Cell 0 at j = 1332: u = 0 + 1332*2 = 2664, B = 1534546, arrivals 127/146. -/
theorem cell0_arrivals :
    iter 127 1534546 = 1 ∧ iter 146 13810913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1534546 ↔ P 13810913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1534546 ≠ iter k 13810913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1332: u = 1 + 1332*4 = 5329, B = 3069586, arrivals 109/128. -/
theorem cell1_arrivals :
    iter 109 3069586 = 1 ∧ iter 128 27626273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3069586 ↔ P 27626273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3069586 ≠ iter k 27626273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1332: u = 7 + 1332*8 = 10663, B = 6141970, arrivals 148/110. -/
theorem cell2_arrivals :
    iter 148 6141970 = 1 ∧ iter 110 55277729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6141970 ↔ P 55277729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 6141970 = iter 147 55277729 := by
  decide +kernel
/-- Cell 3 at j = 1332: u = 11 + 1332*16 = 21323, B = 12282130, arrivals 225/149. -/
theorem cell3_arrivals :
    iter 225 12282130 = 1 ∧ iter 149 110539169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12282130 ↔ P 110539169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 224, value 2. -/
theorem cell3_meet : iter 224 12282130 = iter 224 110539169 := by
  decide +kernel
/-- Cell 4 at j = 1332: u = 19 + 1332*32 = 42643, B = 24562450, arrivals 131/131. -/
theorem cell4_arrivals :
    iter 131 24562450 = 1 ∧ iter 131 221062049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24562450 ↔ P 221062049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 345800. -/
theorem cell4_meet : iter 22 24562450 = iter 22 221062049 := by
  decide +kernel
/-- Cell 5 at j = 1332: u = 3 + 1332*64 = 85251, B = 49104658, arrivals 197/113. -/
theorem cell5_arrivals :
    iter 197 49104658 = 1 ∧ iter 113 441941921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49104658 ↔ P 441941921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 49104658 = iter 196 441941921 := by
  decide +kernel
/-- Cell 6 at j = 1332: u = 99 + 1332*128 = 170595, B = 98262802, arrivals 133/128. -/
theorem cell6_arrivals :
    iter 133 98262802 = 1 ∧ iter 128 884365217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98262802 ↔ P 884365217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 98262802 ≠ iter k 884365217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1332: u = 35 + 1332*256 = 341027, B = 196431634, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 196431634 = 1 ∧ iter 129 1767884705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196431634 ↔ P 1767884705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19665344. -/
theorem cell7_meet : iter 16 196431634 = iter 16 1767884705 := by
  decide +kernel
/-- Cell 8 at j = 1332: u = 419 + 1332*512 = 682403, B = 393064210, arrivals 214/135. -/
theorem cell8_arrivals :
    iter 214 393064210 = 1 ∧ iter 135 3537577889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393064210 ↔ P 3537577889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 393064210 ≠ iter k 3537577889 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1332: u = 675 + 1332*1024 = 1364643, B = 786034450, arrivals 193/201. -/
theorem cell9_arrivals :
    iter 193 786034450 = 1 ∧ iter 201 7074310049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786034450 ↔ P 7074310049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 786034450 = iter 200 7074310049 := by
  decide +kernel
/-- Cell 10 at j = 1332: u = 163 + 1332*2048 = 2728099, B = 1571385106, arrivals 156/305. -/
theorem cell10_arrivals :
    iter 156 1571385106 = 1 ∧ iter 305 14142465953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1571385106 ↔ P 14142465953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1571385106 ≠ iter k 14142465953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1332: u = 1187 + 1332*4096 = 5457059, B = 3143266066, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 3143266066 = 1 ∧ iter 119 28289394593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3143266066 ↔ P 28289394593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 33189068. -/
theorem cell11_meet : iter 24 3143266066 = iter 24 28289394593 := by
  decide +kernel
/-- Cell 12 at j = 1332: u = 7331 + 1332*8192 = 10919075, B = 6289387282, arrivals 85/166. -/
theorem cell12_arrivals :
    iter 85 6289387282 = 1 ∧ iter 166 56604485537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6289387282 ↔ P 56604485537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6289387282 ≠ iter k 56604485537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1332: u = 3235 + 1332*16384 = 21826723, B = 12572192530, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 12572192530 = 1 ∧ iter 167 113149732769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12572192530 ↔ P 113149732769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 60, value 2245169. -/
theorem cell13_meet : iter 60 12572192530 = iter 60 113149732769 := by
  decide +kernel
/-- Cell 14 at j = 1332: u = 11427 + 1332*32768 = 43658403, B = 25147240210, arrivals 160/236. -/
theorem cell14_arrivals :
    iter 160 25147240210 = 1 ∧ iter 236 226325161889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25147240210 ↔ P 226325161889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 25147240210 = iter 235 226325161889 := by
  decide +kernel
/-- Cell 16 at j = 1332: u = 27811 + 1332*131072 = 174615715, B = 100578651922, arrivals 181/170. -/
theorem cell16_arrivals :
    iter 181 100578651922 = 1 ∧ iter 170 905207867297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100578651922 ↔ P 905207867297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 100578651922 ≠ iter k 905207867297 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1332: u = 224419 + 1332*262144 = 349400227, B = 201254530834, arrivals 144/220. -/
theorem cell17_arrivals :
    iter 144 201254530834 = 1 ∧ iter 220 1811290777505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201254530834 ↔ P 1811290777505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 201254530834 = iter 219 1811290777505 := by
  decide +kernel
/-- Cell 18 at j = 1332: u = 93347 + 1332*524288 = 698444963, B = 402304298770, arrivals 140/140. -/
theorem cell18_arrivals :
    iter 140 402304298770 = 1 ∧ iter 140 3620738688929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402304298770 ↔ P 3620738688929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 80, value 36412274. -/
theorem cell18_meet : iter 80 402304298770 = iter 80 3620738688929 := by
  decide +kernel
/-- Cell 28 at j = 1332: u = 409824419 + 1332*452984832 = 603785620643, B = 347780517490450, arrivals 215/177. -/
theorem cell28_arrivals :
    iter 215 347780517490450 = 1 ∧ iter 177 3130024657414049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347780517490450 ↔ P 3130024657414049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 347780517490450 = iter 214 3130024657414049 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1332: [0, 1, 6, 8, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1534546 ≠ iter k 13810913 ∧
    iter k 3069586 ≠ iter k 27626273 ∧
    iter k 98262802 ≠ iter k 884365217 ∧
    iter k 393064210 ≠ iter k 3537577889 ∧
    iter k 1571385106 ≠ iter k 14142465953 ∧
    iter k 6289387282 ≠ iter k 56604485537 ∧
    iter k 100578651922 ≠ iter k 905207867297 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1332

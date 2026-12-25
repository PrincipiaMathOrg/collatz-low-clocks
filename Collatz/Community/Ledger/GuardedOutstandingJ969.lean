set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 969.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 969, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 969 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 969.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ969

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










/-- Cell 0 at j = 969: u = 0 + 969*2 = 1938, B = 1116370, arrivals 90/136. -/
theorem cell0_arrivals :
    iter 90 1116370 = 1 ∧ iter 136 10047329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116370 ↔ P 10047329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 1116370 = iter 135 10047329 := by
  decide +kernel
/-- Cell 1 at j = 969: u = 1 + 969*4 = 3877, B = 2233234, arrivals 80/110. -/
theorem cell1_arrivals :
    iter 80 2233234 = 1 ∧ iter 110 20099105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2233234 ↔ P 20099105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 2233234 = iter 109 20099105 := by
  decide +kernel
/-- Cell 2 at j = 969: u = 7 + 969*8 = 7759, B = 4469266, arrivals 62/84. -/
theorem cell2_arrivals :
    iter 62 4469266 = 1 ∧ iter 84 40223393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4469266 ↔ P 40223393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 83, value 2. -/
theorem cell2_meet : iter 83 4469266 = iter 83 40223393 := by
  decide +kernel
/-- Cell 3 at j = 969: u = 11 + 969*16 = 15515, B = 8936722, arrivals 158/139. -/
theorem cell3_arrivals :
    iter 158 8936722 = 1 ∧ iter 139 80430497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8936722 ↔ P 80430497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8936722 ≠ iter k 80430497 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 969: u = 19 + 969*32 = 31027, B = 17871634, arrivals 194/194. -/
theorem cell4_arrivals :
    iter 194 17871634 = 1 ∧ iter 194 160844705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17871634 ↔ P 160844705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 43193. -/
theorem cell4_meet : iter 145 17871634 = iter 145 160844705 := by
  decide +kernel
/-- Cell 5 at j = 969: u = 3 + 969*64 = 62019, B = 35723026, arrivals 141/168. -/
theorem cell5_arrivals :
    iter 141 35723026 = 1 ∧ iter 168 321507233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35723026 ↔ P 321507233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 35723026 ≠ iter k 321507233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 969: u = 99 + 969*128 = 124131, B = 71499538, arrivals 142/142. -/
theorem cell6_arrivals :
    iter 142 71499538 = 1 ∧ iter 142 643495841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71499538 ↔ P 643495841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 12079172. -/
theorem cell6_meet : iter 20 71499538 = iter 20 643495841 := by
  decide +kernel
/-- Cell 7 at j = 969: u = 35 + 969*256 = 248099, B = 142905106, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 142905106 = 1 ∧ iter 113 1286145953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142905106 ↔ P 1286145953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 21459971. -/
theorem cell7_meet : iter 17 142905106 = iter 17 1286145953 := by
  decide +kernel
/-- Cell 8 at j = 969: u = 419 + 969*512 = 496547, B = 286011154, arrivals 190/190. -/
theorem cell8_arrivals :
    iter 190 286011154 = 1 ∧ iter 190 2574100385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286011154 ↔ P 2574100385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 16106294. -/
theorem cell8_meet : iter 20 286011154 = iter 20 2574100385 := by
  decide +kernel
/-- Cell 9 at j = 969: u = 675 + 969*1024 = 992931, B = 571928338, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 571928338 = 1 ∧ iter 134 5147355041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571928338 ↔ P 5147355041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 16103648. -/
theorem cell9_meet : iter 21 571928338 = iter 21 5147355041 := by
  decide +kernel
/-- Cell 10 at j = 969: u = 163 + 969*2048 = 1984675, B = 1143172882, arrivals 89/135. -/
theorem cell10_arrivals :
    iter 89 1143172882 = 1 ∧ iter 135 10288555937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143172882 ↔ P 10288555937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 1143172882 = iter 134 10288555937 := by
  decide +kernel
/-- Cell 11 at j = 969: u = 1187 + 969*4096 = 3970211, B = 2286841618, arrivals 174/193. -/
theorem cell11_arrivals :
    iter 174 2286841618 = 1 ∧ iter 193 20581574561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2286841618 ↔ P 20581574561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2286841618 ≠ iter k 20581574561 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 969: u = 7331 + 969*8192 = 7945379, B = 4576538386, arrivals 91/202. -/
theorem cell12_arrivals :
    iter 91 4576538386 = 1 ∧ iter 202 41188845473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4576538386 ↔ P 41188845473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4576538386 ≠ iter k 41188845473 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 969: u = 3235 + 969*16384 = 15879331, B = 9146494738, arrivals 92/92. -/
theorem cell13_arrivals :
    iter 92 9146494738 = 1 ∧ iter 92 82318452641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9146494738 ↔ P 82318452641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 32, value 30557207. -/
theorem cell13_meet : iter 32 9146494738 = iter 32 82318452641 := by
  decide +kernel
/-- Cell 14 at j = 969: u = 11427 + 969*32768 = 31763619, B = 18295844626, arrivals 150/215. -/
theorem cell14_arrivals :
    iter 150 18295844626 = 1 ∧ iter 215 164662601633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18295844626 ↔ P 164662601633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18295844626 ≠ iter k 164662601633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 969: u = 27811 + 969*131072 = 127036579, B = 73173069586, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 73173069586 = 1 ∧ iter 179 658557626273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73173069586 ↔ P 658557626273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 20371781. -/
theorem cell16_meet : iter 34 73173069586 = iter 34 658557626273 := by
  decide +kernel
/-- Cell 17 at j = 969: u = 224419 + 969*262144 = 254241955, B = 146443366162, arrivals 142/207. -/
theorem cell17_arrivals :
    iter 142 146443366162 = 1 ∧ iter 207 1317990295457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146443366162 ↔ P 1317990295457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 146443366162 ≠ iter k 1317990295457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 969: u = 93347 + 969*524288 = 508128419, B = 292681969426, arrivals 181/135. -/
theorem cell18_arrivals :
    iter 181 292681969426 = 1 ∧ iter 135 2634137724833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292681969426 ↔ P 2634137724833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 292681969426 = iter 180 2634137724833 := by
  decide +kernel
/-- Cell 28 at j = 969: u = 409824419 + 969*452984832 = 439352126627, B = 253066824937234, arrivals 270/270. -/
theorem cell28_arrivals :
    iter 270 253066824937234 = 1 ∧ iter 270 2277601424435105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253066824937234 ↔ P 2277601424435105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 178339674800. -/
theorem cell28_meet : iter 39 253066824937234 = iter 39 2277601424435105 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 969: [3, 5, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8936722 ≠ iter k 80430497 ∧
    iter k 35723026 ≠ iter k 321507233 ∧
    iter k 2286841618 ≠ iter k 20581574561 ∧
    iter k 4576538386 ≠ iter k 41188845473 ∧
    iter k 18295844626 ≠ iter k 164662601633 ∧
    iter k 146443366162 ≠ iter k 1317990295457 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ969

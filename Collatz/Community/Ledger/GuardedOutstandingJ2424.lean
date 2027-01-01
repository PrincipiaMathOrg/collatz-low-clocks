set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2424.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2424, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2424 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2424.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2424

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










/-- Cell 0 at j = 2424: u = 0 + 2424*2 = 4848, B = 2792530, arrivals 93/93. -/
theorem cell0_arrivals :
    iter 93 2792530 = 1 ∧ iter 93 25132769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2792530 ↔ P 25132769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 176915. -/
theorem cell0_meet : iter 23 2792530 = iter 23 25132769 := by
  decide +kernel
/-- Cell 1 at j = 2424: u = 1 + 2424*4 = 9697, B = 5585554, arrivals 121/113. -/
theorem cell1_arrivals :
    iter 121 5585554 = 1 ∧ iter 113 50269985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5585554 ↔ P 50269985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 5585554 = iter 120 50269985 := by
  decide +kernel
/-- Cell 2 at j = 2424: u = 7 + 2424*8 = 19399, B = 11173906, arrivals 95/282. -/
theorem cell2_arrivals :
    iter 95 11173906 = 1 ∧ iter 282 100565153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11173906 ↔ P 100565153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11173906 ≠ iter k 100565153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2424: u = 11 + 2424*16 = 38795, B = 22346002, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 22346002 = 1 ∧ iter 96 201114017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22346002 ↔ P 201114017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 38. -/
theorem cell3_meet : iter 81 22346002 = iter 81 201114017 := by
  decide +kernel
/-- Cell 4 at j = 2424: u = 19 + 2424*32 = 77587, B = 44690194, arrivals 62/124. -/
theorem cell4_arrivals :
    iter 62 44690194 = 1 ∧ iter 124 402211745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44690194 ↔ P 402211745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 44690194 = iter 123 402211745 := by
  decide +kernel
/-- Cell 5 at j = 2424: u = 3 + 2424*64 = 155139, B = 89360146, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 89360146 = 1 ∧ iter 98 804241313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89360146 ↔ P 804241313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 251894. -/
theorem cell5_meet : iter 37 89360146 = iter 37 804241313 := by
  decide +kernel
/-- Cell 6 at j = 2424: u = 99 + 2424*128 = 310371, B = 178773778, arrivals 99/240. -/
theorem cell6_arrivals :
    iter 99 178773778 = 1 ∧ iter 240 1608964001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178773778 ↔ P 1608964001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 178773778 ≠ iter k 1608964001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2424: u = 35 + 2424*256 = 620579, B = 357453586, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 357453586 = 1 ∧ iter 127 3217082273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357453586 ↔ P 3217082273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35785721. -/
theorem cell7_meet : iter 16 357453586 = iter 16 3217082273 := by
  decide +kernel
/-- Cell 8 at j = 2424: u = 419 + 2424*512 = 1241507, B = 715108114, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 715108114 = 1 ∧ iter 166 6435973025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715108114 ↔ P 6435973025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 53693669. -/
theorem cell8_meet : iter 18 715108114 = iter 18 6435973025 := by
  decide +kernel
/-- Cell 9 at j = 2424: u = 675 + 2424*1024 = 2482851, B = 1430122258, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 1430122258 = 1 ∧ iter 102 12871100321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1430122258 ↔ P 12871100321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 478325. -/
theorem cell9_meet : iter 48 1430122258 = iter 48 12871100321 := by
  decide +kernel
/-- Cell 10 at j = 2424: u = 163 + 2424*2048 = 4964515, B = 2859560722, arrivals 68/206. -/
theorem cell10_arrivals :
    iter 68 2859560722 = 1 ∧ iter 206 25736046497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2859560722 ↔ P 25736046497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 205, value 2. -/
theorem cell10_meet : iter 205 2859560722 = iter 205 25736046497 := by
  decide +kernel
/-- Cell 11 at j = 2424: u = 1187 + 2424*4096 = 9929891, B = 5719617298, arrivals 207/199. -/
theorem cell11_arrivals :
    iter 207 5719617298 = 1 ∧ iter 199 51476555681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5719617298 ↔ P 51476555681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 206, value 2. -/
theorem cell11_meet : iter 206 5719617298 = iter 206 51476555681 := by
  decide +kernel
/-- Cell 12 at j = 2424: u = 7331 + 2424*8192 = 19864739, B = 11442089746, arrivals 135/135. -/
theorem cell12_arrivals :
    iter 135 11442089746 = 1 ∧ iter 135 102978807713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11442089746 ↔ P 102978807713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 66, value 862040. -/
theorem cell12_meet : iter 66 11442089746 = iter 66 102978807713 := by
  decide +kernel
/-- Cell 13 at j = 2424: u = 3235 + 2424*16384 = 39718051, B = 22877597458, arrivals 171/358. -/
theorem cell13_arrivals :
    iter 171 22877597458 = 1 ∧ iter 358 205898377121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22877597458 ↔ P 205898377121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22877597458 ≠ iter k 205898377121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2424: u = 11427 + 2424*32768 = 79441059, B = 45758050066, arrivals 137/110. -/
theorem cell14_arrivals :
    iter 137 45758050066 = 1 ∧ iter 110 411822450593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45758050066 ↔ P 411822450593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45758050066 ≠ iter k 411822450593 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2424: u = 27811 + 2424*131072 = 317746339, B = 183021891346, arrivals 112/112. -/
theorem cell16_arrivals :
    iter 112 183021891346 = 1 ∧ iter 112 1647197022113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183021891346 ↔ P 1647197022113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 183642572. -/
theorem cell16_meet : iter 48 183021891346 = iter 48 1647197022113 := by
  decide +kernel
/-- Cell 17 at j = 2424: u = 224419 + 2424*262144 = 635661475, B = 366141009682, arrivals 137/186. -/
theorem cell17_arrivals :
    iter 137 366141009682 = 1 ∧ iter 186 3295269087137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366141009682 ↔ P 3295269087137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 366141009682 ≠ iter k 3295269087137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2424: u = 93347 + 2424*524288 = 1270967459, B = 732077256466, arrivals 111/114. -/
theorem cell18_arrivals :
    iter 111 732077256466 = 1 ∧ iter 114 6588695308193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732077256466 ↔ P 6588695308193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 732077256466 ≠ iter k 6588695308193 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2424: u = 409824419 + 2424*452984832 = 1098445057187, B = 632704352939794, arrivals 322/227. -/
theorem cell28_arrivals :
    iter 322 632704352939794 = 1 ∧ iter 227 5694339176458145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632704352939794 ↔ P 5694339176458145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 632704352939794 ≠ iter k 5694339176458145 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2424: [2, 6, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11173906 ≠ iter k 100565153 ∧
    iter k 178773778 ≠ iter k 1608964001 ∧
    iter k 22877597458 ≠ iter k 205898377121 ∧
    iter k 45758050066 ≠ iter k 411822450593 ∧
    iter k 366141009682 ≠ iter k 3295269087137 ∧
    iter k 732077256466 ≠ iter k 6588695308193 ∧
    iter k 632704352939794 ≠ iter k 5694339176458145 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2424

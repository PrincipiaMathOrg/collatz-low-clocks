set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2423.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2423, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2423 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2423.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2423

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










/-- Cell 0 at j = 2423: u = 0 + 2423*2 = 4846, B = 2791378, arrivals 74/93. -/
theorem cell0_arrivals :
    iter 74 2791378 = 1 ∧ iter 93 25122401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2791378 ↔ P 25122401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2791378 ≠ iter k 25122401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2423: u = 1 + 2423*4 = 9693, B = 5583250, arrivals 113/94. -/
theorem cell1_arrivals :
    iter 113 5583250 = 1 ∧ iter 94 50249249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5583250 ↔ P 50249249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5583250 ≠ iter k 50249249 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2423: u = 7 + 2423*8 = 19391, B = 11169298, arrivals 95/95. -/
theorem cell2_arrivals :
    iter 95 11169298 = 1 ∧ iter 95 100523681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11169298 ↔ P 100523681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 39, value 70841. -/
theorem cell2_meet : iter 39 11169298 = iter 39 100523681 := by
  decide +kernel
/-- Cell 3 at j = 2423: u = 11 + 2423*16 = 38779, B = 22336786, arrivals 107/153. -/
theorem cell3_arrivals :
    iter 107 22336786 = 1 ∧ iter 153 201031073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22336786 ↔ P 201031073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 22336786 = iter 152 201031073 := by
  decide +kernel
/-- Cell 4 at j = 2423: u = 19 + 2423*32 = 77555, B = 44671762, arrivals 162/181. -/
theorem cell4_arrivals :
    iter 162 44671762 = 1 ∧ iter 181 402045857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44671762 ↔ P 402045857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44671762 ≠ iter k 402045857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2423: u = 3 + 2423*64 = 155075, B = 89323282, arrivals 136/155. -/
theorem cell5_arrivals :
    iter 136 89323282 = 1 ∧ iter 155 803909537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89323282 ↔ P 803909537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 89323282 ≠ iter k 803909537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2423: u = 99 + 2423*128 = 310243, B = 178700050, arrivals 102/99. -/
theorem cell6_arrivals :
    iter 102 178700050 = 1 ∧ iter 99 1608300449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178700050 ↔ P 1608300449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 178700050 ≠ iter k 1608300449 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2423: u = 35 + 2423*256 = 620323, B = 357306130, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 357306130 = 1 ∧ iter 130 3215755169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357306130 ↔ P 3215755169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 16977233. -/
theorem cell7_meet : iter 25 357306130 = iter 25 3215755169 := by
  decide +kernel
/-- Cell 8 at j = 2423: u = 419 + 2423*512 = 1240995, B = 714813202, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 714813202 = 1 ∧ iter 158 6433318817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714813202 ↔ P 6433318817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 15095117. -/
theorem cell8_meet : iter 23 714813202 = iter 23 6433318817 := by
  decide +kernel
/-- Cell 9 at j = 2423: u = 675 + 2423*1024 = 2481827, B = 1429532434, arrivals 159/159. -/
theorem cell9_arrivals :
    iter 159 1429532434 = 1 ∧ iter 159 12865791905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1429532434 ↔ P 12865791905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 33961781. -/
theorem cell9_meet : iter 26 1429532434 = iter 26 12865791905 := by
  decide +kernel
/-- Cell 10 at j = 2423: u = 163 + 2423*2048 = 4962467, B = 2858381074, arrivals 168/133. -/
theorem cell10_arrivals :
    iter 168 2858381074 = 1 ∧ iter 133 25725429665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2858381074 ↔ P 25725429665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2858381074 ≠ iter k 25725429665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2423: u = 1187 + 2423*4096 = 9925795, B = 5717258002, arrivals 142/180. -/
theorem cell11_arrivals :
    iter 142 5717258002 = 1 ∧ iter 180 51455322017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5717258002 ↔ P 51455322017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 179, value 2. -/
theorem cell11_meet : iter 179 5717258002 = iter 179 51455322017 := by
  decide +kernel
/-- Cell 12 at j = 2423: u = 7331 + 2423*8192 = 19856547, B = 11437371154, arrivals 105/135. -/
theorem cell12_arrivals :
    iter 105 11437371154 = 1 ∧ iter 135 102936340385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11437371154 ↔ P 102936340385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 2. -/
theorem cell12_meet : iter 134 11437371154 = iter 134 102936340385 := by
  decide +kernel
/-- Cell 13 at j = 2423: u = 3235 + 2423*16384 = 39701667, B = 22868160274, arrivals 144/87. -/
theorem cell13_arrivals :
    iter 144 22868160274 = 1 ∧ iter 87 205813442465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22868160274 ↔ P 205813442465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22868160274 ≠ iter k 205813442465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2423: u = 11427 + 2423*32768 = 79408291, B = 45739175698, arrivals 172/172. -/
theorem cell14_arrivals :
    iter 172 45739175698 = 1 ∧ iter 172 411652581281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45739175698 ↔ P 411652581281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 122384774. -/
theorem cell14_meet : iter 45 45739175698 = iter 45 411652581281 := by
  decide +kernel
/-- Cell 16 at j = 2423: u = 27811 + 2423*131072 = 317615267, B = 182946393874, arrivals 174/147. -/
theorem cell16_arrivals :
    iter 174 182946393874 = 1 ∧ iter 147 1646517544865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182946393874 ↔ P 1646517544865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 182946393874 ≠ iter k 1646517544865 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2423: u = 224419 + 2423*262144 = 635399331, B = 365990014738, arrivals 159/289. -/
theorem cell17_arrivals :
    iter 159 365990014738 = 1 ∧ iter 289 3293910132641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365990014738 ↔ P 3293910132641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 288, value 2. -/
theorem cell17_meet : iter 288 365990014738 = iter 288 3293910132641 := by
  decide +kernel
/-- Cell 18 at j = 2423: u = 93347 + 2423*524288 = 1270443171, B = 731775266578, arrivals 114/114. -/
theorem cell18_arrivals :
    iter 114 731775266578 = 1 ∧ iter 114 6585977399201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731775266578 ↔ P 6585977399201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 5168576. -/
theorem cell18_meet : iter 71 731775266578 = iter 71 6585977399201 := by
  decide +kernel
/-- Cell 28 at j = 2423: u = 409824419 + 2423*452984832 = 1097992072355, B = 632443433676562, arrivals 165/165. -/
theorem cell28_arrivals :
    iter 165 632443433676562 = 1 ∧ iter 165 5691990903089057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632443433676562 ↔ P 5691990903089057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 4705961267. -/
theorem cell28_meet : iter 63 632443433676562 = iter 63 5691990903089057 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2423: [0, 1, 4, 5, 6, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2791378 ≠ iter k 25122401 ∧
    iter k 5583250 ≠ iter k 50249249 ∧
    iter k 44671762 ≠ iter k 402045857 ∧
    iter k 89323282 ≠ iter k 803909537 ∧
    iter k 178700050 ≠ iter k 1608300449 ∧
    iter k 2858381074 ≠ iter k 25725429665 ∧
    iter k 22868160274 ≠ iter k 205813442465 ∧
    iter k 182946393874 ≠ iter k 1646517544865 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2423

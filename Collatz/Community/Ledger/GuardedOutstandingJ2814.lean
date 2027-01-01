set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2814.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2814, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2814 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2814.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2814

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










/-- Cell 0 at j = 2814: u = 0 + 2814*2 = 5628, B = 3241810, arrivals 258/63. -/
theorem cell0_arrivals :
    iter 258 3241810 = 1 ∧ iter 63 29176289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3241810 ↔ P 29176289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3241810 ≠ iter k 29176289 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2814: u = 1 + 2814*4 = 11257, B = 6484114, arrivals 118/80. -/
theorem cell1_arrivals :
    iter 118 6484114 = 1 ∧ iter 80 58357025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6484114 ↔ P 58357025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6484114 = iter 117 58357025 := by
  decide +kernel
/-- Cell 2 at j = 2814: u = 7 + 2814*8 = 22519, B = 12971026, arrivals 81/165. -/
theorem cell2_arrivals :
    iter 81 12971026 = 1 ∧ iter 165 116739233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12971026 ↔ P 116739233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 12971026 = iter 164 116739233 := by
  decide +kernel
/-- Cell 3 at j = 2814: u = 11 + 2814*16 = 45035, B = 25940242, arrivals 85/131. -/
theorem cell3_arrivals :
    iter 85 25940242 = 1 ∧ iter 131 233462177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25940242 ↔ P 233462177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 25940242 = iter 130 233462177 := by
  decide +kernel
/-- Cell 4 at j = 2814: u = 19 + 2814*32 = 90067, B = 51878674, arrivals 56/243. -/
theorem cell4_arrivals :
    iter 56 51878674 = 1 ∧ iter 243 466908065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51878674 ↔ P 466908065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51878674 ≠ iter k 466908065 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2814: u = 3 + 2814*64 = 180099, B = 103737106, arrivals 141/160. -/
theorem cell5_arrivals :
    iter 141 103737106 = 1 ∧ iter 160 933633953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103737106 ↔ P 933633953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103737106 ≠ iter k 933633953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2814: u = 99 + 2814*128 = 360291, B = 207527698, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 207527698 = 1 ∧ iter 169 1867749281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207527698 ↔ P 1867749281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 2773289. -/
theorem cell6_meet : iter 30 207527698 = iter 30 1867749281 := by
  decide +kernel
/-- Cell 7 at j = 2814: u = 35 + 2814*256 = 720419, B = 414961426, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 414961426 = 1 ∧ iter 143 3734652833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414961426 ↔ P 3734652833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 39, value 292430. -/
theorem cell7_meet : iter 39 414961426 = iter 39 3734652833 := by
  decide +kernel
/-- Cell 8 at j = 2814: u = 419 + 2814*512 = 1441187, B = 830123794, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 830123794 = 1 ∧ iter 87 7471114145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830123794 ↔ P 7471114145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 93494378. -/
theorem cell8_meet : iter 19 830123794 = iter 19 7471114145 := by
  decide +kernel
/-- Cell 9 at j = 2814: u = 675 + 2814*1024 = 2882211, B = 1660153618, arrivals 156/156. -/
theorem cell9_arrivals :
    iter 156 1660153618 = 1 ∧ iter 156 14941382561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1660153618 ↔ P 14941382561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 3331568. -/
theorem cell9_meet : iter 47 1660153618 = iter 47 14941382561 := by
  decide +kernel
/-- Cell 10 at j = 2814: u = 163 + 2814*2048 = 5763235, B = 3319623442, arrivals 146/268. -/
theorem cell10_arrivals :
    iter 146 3319623442 = 1 ∧ iter 268 29876610977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3319623442 ↔ P 29876610977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 267, value 2. -/
theorem cell10_meet : iter 267 3319623442 = iter 267 29876610977 := by
  decide +kernel
/-- Cell 11 at j = 2814: u = 1187 + 2814*4096 = 11527331, B = 6639742738, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 6639742738 = 1 ∧ iter 139 59757684641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6639742738 ↔ P 59757684641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 5545622. -/
theorem cell11_meet : iter 34 6639742738 = iter 34 59757684641 := by
  decide +kernel
/-- Cell 12 at j = 2814: u = 7331 + 2814*8192 = 23059619, B = 13282340626, arrivals 140/175. -/
theorem cell12_arrivals :
    iter 140 13282340626 = 1 ∧ iter 175 119541065633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13282340626 ↔ P 119541065633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13282340626 ≠ iter k 119541065633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2814: u = 3235 + 2814*16384 = 46107811, B = 26558099218, arrivals 160/160. -/
theorem cell13_arrivals :
    iter 160 26558099218 = 1 ∧ iter 160 239022892961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26558099218 ↔ P 239022892961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 17765444. -/
theorem cell13_meet : iter 47 26558099218 = iter 47 239022892961 := by
  decide +kernel
/-- Cell 14 at j = 2814: u = 11427 + 2814*32768 = 92220579, B = 53119053586, arrivals 150/169. -/
theorem cell14_arrivals :
    iter 150 53119053586 = 1 ∧ iter 169 478071482273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53119053586 ↔ P 478071482273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53119053586 ≠ iter k 478071482273 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2814: u = 27811 + 2814*131072 = 368864419, B = 212465905426, arrivals 133/201. -/
theorem cell16_arrivals :
    iter 133 212465905426 = 1 ∧ iter 201 1912193148833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212465905426 ↔ P 1912193148833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 212465905426 = iter 200 1912193148833 := by
  decide +kernel
/-- Cell 17 at j = 2814: u = 224419 + 2814*262144 = 737897635, B = 425029037842, arrivals 180/237. -/
theorem cell17_arrivals :
    iter 180 425029037842 = 1 ∧ iter 237 3825261340577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425029037842 ↔ P 3825261340577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 425029037842 ≠ iter k 3825261340577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2814: u = 93347 + 2814*524288 = 1475439779, B = 849853312786, arrivals 203/149. -/
theorem cell18_arrivals :
    iter 203 849853312786 = 1 ∧ iter 149 7648679815073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849853312786 ↔ P 7648679815073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 849853312786 = iter 202 7648679815073 := by
  decide +kernel
/-- Cell 28 at j = 2814: u = 409824419 + 2814*452984832 = 1275109141667, B = 734462865600274, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 734462865600274 = 1 ∧ iter 254 6610165790402465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734462865600274 ↔ P 6610165790402465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 90, value 584259041. -/
theorem cell28_meet : iter 90 734462865600274 = iter 90 6610165790402465 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2814: [0, 4, 5, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3241810 ≠ iter k 29176289 ∧
    iter k 51878674 ≠ iter k 466908065 ∧
    iter k 103737106 ≠ iter k 933633953 ∧
    iter k 13282340626 ≠ iter k 119541065633 ∧
    iter k 53119053586 ≠ iter k 478071482273 ∧
    iter k 425029037842 ≠ iter k 3825261340577 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2814

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3336.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3336, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3336 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3336.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3336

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










/-- Cell 0 at j = 3336: u = 0 + 3336*2 = 6672, B = 3843154, arrivals 122/152. -/
theorem cell0_arrivals :
    iter 122 3843154 = 1 ∧ iter 152 34588385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3843154 ↔ P 34588385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3843154 = iter 151 34588385 := by
  decide +kernel
/-- Cell 1 at j = 3336: u = 1 + 3336*4 = 13345, B = 7686802, arrivals 53/123. -/
theorem cell1_arrivals :
    iter 53 7686802 = 1 ∧ iter 123 69181217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7686802 ↔ P 69181217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7686802 = iter 122 69181217 := by
  decide +kernel
/-- Cell 2 at j = 3336: u = 7 + 3336*8 = 26695, B = 15376402, arrivals 86/162. -/
theorem cell2_arrivals :
    iter 86 15376402 = 1 ∧ iter 162 138387617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15376402 ↔ P 138387617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15376402 = iter 161 138387617 := by
  decide +kernel
/-- Cell 3 at j = 3336: u = 11 + 3336*16 = 53387, B = 30750994, arrivals 98/155. -/
theorem cell3_arrivals :
    iter 98 30750994 = 1 ∧ iter 155 276758945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30750994 ↔ P 276758945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30750994 ≠ iter k 276758945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3336: u = 19 + 3336*32 = 106771, B = 61500178, arrivals 145/145. -/
theorem cell4_arrivals :
    iter 145 61500178 = 1 ∧ iter 145 553501601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61500178 ↔ P 553501601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 5844305. -/
theorem cell4_meet : iter 24 61500178 = iter 24 553501601 := by
  decide +kernel
/-- Cell 5 at j = 3336: u = 3 + 3336*64 = 213507, B = 122980114, arrivals 92/173. -/
theorem cell5_arrivals :
    iter 92 122980114 = 1 ∧ iter 173 1106821025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122980114 ↔ P 1106821025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122980114 ≠ iter k 1106821025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3336: u = 99 + 3336*128 = 427107, B = 246013714, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 246013714 = 1 ∧ iter 147 2214123425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246013714 ↔ P 2214123425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 15585635. -/
theorem cell6_meet : iter 23 246013714 = iter 23 2214123425 := by
  decide +kernel
/-- Cell 7 at j = 3336: u = 35 + 3336*256 = 854051, B = 491933458, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 491933458 = 1 ∧ iter 167 4427401121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491933458 ↔ P 4427401121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49248893. -/
theorem cell7_meet : iter 16 491933458 = iter 16 4427401121 := by
  decide +kernel
/-- Cell 8 at j = 3336: u = 419 + 3336*512 = 1708451, B = 984067858, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 984067858 = 1 ∧ iter 130 8856610721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984067858 ↔ P 8856610721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 73888427. -/
theorem cell8_meet : iter 18 984067858 = iter 18 8856610721 := by
  decide +kernel
/-- Cell 9 at j = 3336: u = 675 + 3336*1024 = 3416739, B = 1968041746, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 1968041746 = 1 ∧ iter 142 17712375713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1968041746 ↔ P 17712375713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 41560256. -/
theorem cell9_meet : iter 23 1968041746 = iter 23 17712375713 := by
  decide +kernel
/-- Cell 10 at j = 3336: u = 163 + 3336*2048 = 6832291, B = 3935399698, arrivals 94/97. -/
theorem cell10_arrivals :
    iter 94 3935399698 = 1 ∧ iter 97 35418597281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3935399698 ↔ P 35418597281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3935399698 ≠ iter k 35418597281 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3336: u = 1187 + 3336*4096 = 13665443, B = 7871295250, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 7871295250 = 1 ∧ iter 114 70841657249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7871295250 ↔ P 70841657249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 11687528. -/
theorem cell11_meet : iter 30 7871295250 = iter 30 70841657249 := by
  decide +kernel
/-- Cell 12 at j = 3336: u = 7331 + 3336*8192 = 27335843, B = 15745445650, arrivals 107/107. -/
theorem cell12_arrivals :
    iter 107 15745445650 = 1 ∧ iter 107 141709010849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15745445650 ↔ P 141709010849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 73, value 250229. -/
theorem cell12_meet : iter 73 15745445650 = iter 73 141709010849 := by
  decide +kernel
/-- Cell 13 at j = 3336: u = 3235 + 3336*16384 = 54660259, B = 31484309266, arrivals 138/116. -/
theorem cell13_arrivals :
    iter 138 31484309266 = 1 ∧ iter 116 283358783393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31484309266 ↔ P 283358783393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 137, value 2. -/
theorem cell13_meet : iter 137 31484309266 = iter 137 283358783393 := by
  decide +kernel
/-- Cell 14 at j = 3336: u = 11427 + 3336*32768 = 109325475, B = 62971473682, arrivals 147/147. -/
theorem cell14_arrivals :
    iter 147 62971473682 = 1 ∧ iter 147 566743263137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62971473682 ↔ P 566743263137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 280505612. -/
theorem cell14_meet : iter 30 62971473682 = iter 30 566743263137 := by
  decide +kernel
/-- Cell 16 at j = 3336: u = 27811 + 3336*131072 = 437284003, B = 251875585810, arrivals 184/141. -/
theorem cell16_arrivals :
    iter 184 251875585810 = 1 ∧ iter 141 2266880272289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251875585810 ↔ P 2266880272289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 251875585810 ≠ iter k 2266880272289 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3336: u = 224419 + 3336*262144 = 874736803, B = 503848398610, arrivals 150/139. -/
theorem cell17_arrivals :
    iter 150 503848398610 = 1 ∧ iter 139 4534635587489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503848398610 ↔ P 4534635587489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 503848398610 ≠ iter k 4534635587489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3336: u = 93347 + 3336*524288 = 1749118115, B = 1007492034322, arrivals 121/154. -/
theorem cell18_arrivals :
    iter 121 1007492034322 = 1 ∧ iter 154 9067428308897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007492034322 ↔ P 9067428308897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1007492034322 ≠ iter k 9067428308897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3336: u = 409824419 + 3336*452984832 = 1511567223971, B = 870662721007378, arrivals 118/145. -/
theorem cell28_arrivals :
    iter 118 870662721007378 = 1 ∧ iter 145 7835964489066401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870662721007378 ↔ P 7835964489066401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 870662721007378 ≠ iter k 7835964489066401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3336: [3, 5, 10, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 30750994 ≠ iter k 276758945 ∧
    iter k 122980114 ≠ iter k 1106821025 ∧
    iter k 3935399698 ≠ iter k 35418597281 ∧
    iter k 251875585810 ≠ iter k 2266880272289 ∧
    iter k 503848398610 ≠ iter k 4534635587489 ∧
    iter k 1007492034322 ≠ iter k 9067428308897 ∧
    iter k 870662721007378 ≠ iter k 7835964489066401 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3336

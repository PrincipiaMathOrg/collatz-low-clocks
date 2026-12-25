set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1434.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1434, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1434 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1434.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1434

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










/-- Cell 0 at j = 1434: u = 0 + 1434*2 = 2868, B = 1652050, arrivals 124/97. -/
theorem cell0_arrivals :
    iter 124 1652050 = 1 ∧ iter 97 14868449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1652050 ↔ P 14868449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1652050 ≠ iter k 14868449 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1434: u = 1 + 1434*4 = 5737, B = 3304594, arrivals 136/98. -/
theorem cell1_arrivals :
    iter 136 3304594 = 1 ∧ iter 98 29741345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3304594 ↔ P 29741345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 3304594 = iter 135 29741345 := by
  decide +kernel
/-- Cell 2 at j = 1434: u = 7 + 1434*8 = 11479, B = 6611986, arrivals 118/145. -/
theorem cell2_arrivals :
    iter 118 6611986 = 1 ∧ iter 145 59507873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6611986 ↔ P 59507873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6611986 ≠ iter k 59507873 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1434: u = 11 + 1434*16 = 22955, B = 13222162, arrivals 119/203. -/
theorem cell3_arrivals :
    iter 119 13222162 = 1 ∧ iter 203 118999457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13222162 ↔ P 118999457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 202, value 2. -/
theorem cell3_meet : iter 202 13222162 = iter 202 118999457 := by
  decide +kernel
/-- Cell 4 at j = 1434: u = 19 + 1434*32 = 45907, B = 26442514, arrivals 101/204. -/
theorem cell4_arrivals :
    iter 101 26442514 = 1 ∧ iter 204 237982625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26442514 ↔ P 237982625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26442514 ≠ iter k 237982625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1434: u = 3 + 1434*64 = 91779, B = 52864786, arrivals 102/205. -/
theorem cell5_arrivals :
    iter 102 52864786 = 1 ∧ iter 205 475783073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52864786 ↔ P 475783073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 52864786 ≠ iter k 475783073 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1434: u = 99 + 1434*128 = 183651, B = 105783058, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 105783058 = 1 ∧ iter 103 952047521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105783058 ↔ P 952047521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 88, value 38. -/
theorem cell6_meet : iter 88 105783058 = iter 88 952047521 := by
  decide +kernel
/-- Cell 7 at j = 1434: u = 35 + 1434*256 = 367139, B = 211472146, arrivals 131/134. -/
theorem cell7_arrivals :
    iter 131 211472146 = 1 ∧ iter 134 1903249313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211472146 ↔ P 1903249313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 211472146 ≠ iter k 1903249313 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1434: u = 419 + 1434*512 = 734627, B = 423145234, arrivals 216/216. -/
theorem cell8_arrivals :
    iter 216 423145234 = 1 ∧ iter 216 3808307105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423145234 ↔ P 3808307105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 361899839. -/
theorem cell8_meet : iter 24 423145234 = iter 24 3808307105 := by
  decide +kernel
/-- Cell 9 at j = 1434: u = 675 + 1434*1024 = 1469091, B = 846196498, arrivals 106/209. -/
theorem cell9_arrivals :
    iter 106 846196498 = 1 ∧ iter 209 7615768481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846196498 ↔ P 7615768481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 846196498 ≠ iter k 7615768481 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1434: u = 163 + 1434*2048 = 2936995, B = 1691709202, arrivals 134/107. -/
theorem cell10_arrivals :
    iter 134 1691709202 = 1 ∧ iter 107 15225382817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1691709202 ↔ P 15225382817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1691709202 ≠ iter k 15225382817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1434: u = 1187 + 1434*4096 = 5874851, B = 3383914258, arrivals 138/135. -/
theorem cell11_arrivals :
    iter 138 3383914258 = 1 ∧ iter 135 30455228321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3383914258 ↔ P 30455228321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3383914258 ≠ iter k 30455228321 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1434: u = 7331 + 1434*8192 = 11754659, B = 6770683666, arrivals 109/277. -/
theorem cell12_arrivals :
    iter 109 6770683666 = 1 ∧ iter 277 60936152993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6770683666 ↔ P 60936152993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 276, value 2. -/
theorem cell12_meet : iter 276 6770683666 = iter 276 60936152993 := by
  decide +kernel
/-- Cell 13 at j = 1434: u = 3235 + 1434*16384 = 23497891, B = 13534785298, arrivals 148/110. -/
theorem cell13_arrivals :
    iter 148 13534785298 = 1 ∧ iter 110 121813067681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13534785298 ↔ P 121813067681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 147, value 2. -/
theorem cell13_meet : iter 147 13534785298 = iter 147 121813067681 := by
  decide +kernel
/-- Cell 14 at j = 1434: u = 11427 + 1434*32768 = 47000739, B = 27072425746, arrivals 195/138. -/
theorem cell14_arrivals :
    iter 195 27072425746 = 1 ∧ iter 138 243651831713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27072425746 ↔ P 243651831713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27072425746 ≠ iter k 243651831713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1434: u = 27811 + 1434*131072 = 187985059, B = 108279394066, arrivals 197/140. -/
theorem cell16_arrivals :
    iter 197 108279394066 = 1 ∧ iter 140 974514546593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108279394066 ↔ P 974514546593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 108279394066 ≠ iter k 974514546593 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1434: u = 224419 + 1434*262144 = 376138915, B = 216656015122, arrivals 225/114. -/
theorem cell17_arrivals :
    iter 225 216656015122 = 1 ∧ iter 114 1949904136097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216656015122 ↔ P 1949904136097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 216656015122 ≠ iter k 1949904136097 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1434: u = 93347 + 1434*524288 = 751922339, B = 433107267346, arrivals 145/164. -/
theorem cell18_arrivals :
    iter 145 433107267346 = 1 ∧ iter 164 3897965406113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433107267346 ↔ P 3897965406113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 433107267346 ≠ iter k 3897965406113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1434: u = 409824419 + 1434*452984832 = 649990073507, B = 374394282340114, arrivals 169/204. -/
theorem cell28_arrivals :
    iter 169 374394282340114 = 1 ∧ iter 204 3369548541061025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374394282340114 ↔ P 3369548541061025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 374394282340114 ≠ iter k 3369548541061025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 1434: [0, 2, 4, 5, 7, 9, 10, 11, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1652050 ≠ iter k 14868449 ∧
    iter k 6611986 ≠ iter k 59507873 ∧
    iter k 26442514 ≠ iter k 237982625 ∧
    iter k 52864786 ≠ iter k 475783073 ∧
    iter k 211472146 ≠ iter k 1903249313 ∧
    iter k 846196498 ≠ iter k 7615768481 ∧
    iter k 1691709202 ≠ iter k 15225382817 ∧
    iter k 3383914258 ≠ iter k 30455228321 ∧
    iter k 27072425746 ≠ iter k 243651831713 ∧
    iter k 108279394066 ≠ iter k 974514546593 ∧
    iter k 216656015122 ≠ iter k 1949904136097 ∧
    iter k 433107267346 ≠ iter k 3897965406113 ∧
    iter k 374394282340114 ≠ iter k 3369548541061025 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1434

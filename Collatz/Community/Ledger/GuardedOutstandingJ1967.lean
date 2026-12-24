set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1967.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1967, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1967 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1967.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1967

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










/-- Cell 0 at j = 1967: u = 0 + 1967*2 = 3934, B = 2266066, arrivals 164/118. -/
theorem cell0_arrivals :
    iter 164 2266066 = 1 ∧ iter 118 20394593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2266066 ↔ P 20394593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 163, value 2. -/
theorem cell0_meet : iter 163 2266066 = iter 163 20394593 := by
  decide +kernel
/-- Cell 1 at j = 1967: u = 1 + 1967*4 = 7869, B = 4532626, arrivals 62/92. -/
theorem cell1_arrivals :
    iter 62 4532626 = 1 ∧ iter 92 40793633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4532626 ↔ P 40793633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 91, value 2. -/
theorem cell1_meet : iter 91 4532626 = iter 91 40793633 := by
  decide +kernel
/-- Cell 2 at j = 1967: u = 7 + 1967*8 = 15743, B = 9068050, arrivals 166/101. -/
theorem cell2_arrivals :
    iter 166 9068050 = 1 ∧ iter 101 81612449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9068050 ↔ P 81612449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9068050 ≠ iter k 81612449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1967: u = 11 + 1967*16 = 31483, B = 18134290, arrivals 67/67. -/
theorem cell3_arrivals :
    iter 67 18134290 = 1 ∧ iter 67 163208609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18134290 ↔ P 163208609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 121169. -/
theorem cell3_meet : iter 31 18134290 = iter 31 163208609 := by
  decide +kernel
/-- Cell 4 at j = 1967: u = 19 + 1967*32 = 62963, B = 36266770, arrivals 141/65. -/
theorem cell4_arrivals :
    iter 141 36266770 = 1 ∧ iter 65 326400929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36266770 ↔ P 326400929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 36266770 = iter 140 326400929 := by
  decide +kernel
/-- Cell 5 at j = 1967: u = 3 + 1967*64 = 125891, B = 72513298, arrivals 115/142. -/
theorem cell5_arrivals :
    iter 115 72513298 = 1 ∧ iter 142 652619681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72513298 ↔ P 652619681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72513298 ≠ iter k 652619681 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1967: u = 99 + 1967*128 = 251875, B = 145080082, arrivals 143/67. -/
theorem cell6_arrivals :
    iter 143 145080082 = 1 ∧ iter 67 1305720737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145080082 ↔ P 1305720737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 142, value 2. -/
theorem cell6_meet : iter 142 145080082 = iter 142 1305720737 := by
  decide +kernel
/-- Cell 7 at j = 1967: u = 35 + 1967*256 = 503587, B = 290066194, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 290066194 = 1 ∧ iter 106 2610595745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290066194 ↔ P 2610595745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 65338589. -/
theorem cell7_meet : iter 18 290066194 = iter 18 2610595745 := by
  decide +kernel
/-- Cell 8 at j = 1967: u = 419 + 1967*512 = 1007523, B = 580333330, arrivals 183/134. -/
theorem cell8_arrivals :
    iter 183 580333330 = 1 ∧ iter 134 5222999969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580333330 ↔ P 5222999969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 580333330 ≠ iter k 5222999969 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1967: u = 675 + 1967*1024 = 2014883, B = 1160572690, arrivals 146/135. -/
theorem cell9_arrivals :
    iter 146 1160572690 = 1 ∧ iter 135 10445154209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1160572690 ↔ P 10445154209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1160572690 ≠ iter k 10445154209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1967: u = 163 + 1967*2048 = 4028579, B = 2320461586, arrivals 109/109. -/
theorem cell10_arrivals :
    iter 109 2320461586 = 1 ∧ iter 109 20884154273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2320461586 ↔ P 20884154273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 88, value 821. -/
theorem cell10_meet : iter 88 2320461586 = iter 88 20884154273 := by
  decide +kernel
/-- Cell 11 at j = 1967: u = 1187 + 1967*4096 = 8058019, B = 4641419026, arrivals 194/194. -/
theorem cell11_arrivals :
    iter 194 4641419026 = 1 ∧ iter 194 41772771233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4641419026 ↔ P 41772771233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 4720700. -/
theorem cell11_meet : iter 67 4641419026 = iter 67 41772771233 := by
  decide +kernel
/-- Cell 12 at j = 1967: u = 7331 + 1967*8192 = 16120995, B = 9285693202, arrivals 130/187. -/
theorem cell12_arrivals :
    iter 130 9285693202 = 1 ∧ iter 187 83571238817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9285693202 ↔ P 83571238817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9285693202 ≠ iter k 83571238817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1967: u = 3235 + 1967*16384 = 32230563, B = 18564804370, arrivals 77/123. -/
theorem cell13_arrivals :
    iter 77 18564804370 = 1 ∧ iter 123 167083239329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18564804370 ↔ P 167083239329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 122, value 2. -/
theorem cell13_meet : iter 122 18564804370 = iter 122 167083239329 := by
  decide +kernel
/-- Cell 14 at j = 1967: u = 11427 + 1967*32768 = 64466083, B = 37132463890, arrivals 140/178. -/
theorem cell14_arrivals :
    iter 140 37132463890 = 1 ∧ iter 178 334192175009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37132463890 ↔ P 334192175009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 37132463890 = iter 177 334192175009 := by
  decide +kernel
/-- Cell 16 at j = 1967: u = 27811 + 1967*131072 = 257846435, B = 148519546642, arrivals 180/153. -/
theorem cell16_arrivals :
    iter 180 148519546642 = 1 ∧ iter 153 1336675919777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148519546642 ↔ P 1336675919777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 148519546642 ≠ iter k 1336675919777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1967: u = 224419 + 1967*262144 = 515861667, B = 297136320274, arrivals 303/143. -/
theorem cell17_arrivals :
    iter 303 297136320274 = 1 ∧ iter 143 2674226882465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297136320274 ↔ P 2674226882465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 302, value 2. -/
theorem cell17_meet : iter 302 297136320274 = iter 302 2674226882465 := by
  decide +kernel
/-- Cell 18 at j = 1967: u = 93347 + 1967*524288 = 1031367843, B = 594067877650, arrivals 109/155. -/
theorem cell18_arrivals :
    iter 109 594067877650 = 1 ∧ iter 155 5346610898849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594067877650 ↔ P 5346610898849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 154, value 2. -/
theorem cell18_meet : iter 154 594067877650 = iter 154 5346610898849 := by
  decide +kernel
/-- Cell 28 at j = 1967: u = 409824419 + 1967*452984832 = 891430988963, B = 513464249642770, arrivals 271/187. -/
theorem cell28_arrivals :
    iter 271 513464249642770 = 1 ∧ iter 187 4621178246784929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513464249642770 ↔ P 4621178246784929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 513464249642770 = iter 270 4621178246784929 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1967: [2, 5, 8, 9, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9068050 ≠ iter k 81612449 ∧
    iter k 72513298 ≠ iter k 652619681 ∧
    iter k 580333330 ≠ iter k 5222999969 ∧
    iter k 1160572690 ≠ iter k 10445154209 ∧
    iter k 9285693202 ≠ iter k 83571238817 ∧
    iter k 148519546642 ≠ iter k 1336675919777 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1967

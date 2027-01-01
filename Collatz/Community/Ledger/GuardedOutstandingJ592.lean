set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 592.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 592, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 592 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 592.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ592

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










/-- Cell 0 at j = 592: u = 0 + 592*2 = 1184, B = 682066, arrivals 129/110. -/
theorem cell0_arrivals :
    iter 129 682066 = 1 ∧ iter 110 6138593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682066 ↔ P 6138593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 682066 ≠ iter k 6138593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 592: u = 1 + 592*4 = 2369, B = 1364626, arrivals 130/130. -/
theorem cell1_arrivals :
    iter 130 1364626 = 1 ∧ iter 130 12281633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1364626 ↔ P 12281633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 291782. -/
theorem cell1_meet : iter 26 1364626 = iter 26 12281633 := by
  decide +kernel
/-- Cell 2 at j = 592: u = 7 + 592*8 = 4743, B = 2732050, arrivals 169/74. -/
theorem cell2_arrivals :
    iter 169 2732050 = 1 ∧ iter 74 24588449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2732050 ↔ P 24588449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2732050 ≠ iter k 24588449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 592: u = 11 + 592*16 = 9483, B = 5462290, arrivals 132/151. -/
theorem cell3_arrivals :
    iter 132 5462290 = 1 ∧ iter 151 49160609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5462290 ↔ P 49160609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5462290 ≠ iter k 49160609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 592: u = 19 + 592*32 = 18963, B = 10922770, arrivals 133/79. -/
theorem cell4_arrivals :
    iter 133 10922770 = 1 ∧ iter 79 98304929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10922770 ↔ P 98304929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 10922770 = iter 132 98304929 := by
  decide +kernel
/-- Cell 5 at j = 592: u = 3 + 592*64 = 37891, B = 21825298, arrivals 77/153. -/
theorem cell5_arrivals :
    iter 77 21825298 = 1 ∧ iter 153 196427681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21825298 ↔ P 196427681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 21825298 = iter 152 196427681 := by
  decide +kernel
/-- Cell 6 at j = 592: u = 99 + 592*128 = 75875, B = 43704082, arrivals 135/192. -/
theorem cell6_arrivals :
    iter 135 43704082 = 1 ∧ iter 192 393336737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43704082 ↔ P 393336737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 43704082 ≠ iter k 393336737 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 592: u = 35 + 592*256 = 151587, B = 87314194, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 87314194 = 1 ∧ iter 117 785827745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87314194 ↔ P 785827745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8741279. -/
theorem cell7_meet : iter 16 87314194 = iter 16 785827745 := by
  decide +kernel
/-- Cell 8 at j = 592: u = 419 + 592*512 = 303523, B = 174829330, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 174829330 = 1 ∧ iter 132 1573463969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174829330 ↔ P 1573463969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 13127006. -/
theorem cell8_meet : iter 18 174829330 = iter 18 1573463969 := by
  decide +kernel
/-- Cell 9 at j = 592: u = 675 + 592*1024 = 606883, B = 349564690, arrivals 157/84. -/
theorem cell9_arrivals :
    iter 157 349564690 = 1 ∧ iter 84 3146082209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349564690 ↔ P 3146082209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 349564690 ≠ iter k 3146082209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 592: u = 163 + 592*2048 = 1212579, B = 698445586, arrivals 85/120. -/
theorem cell10_arrivals :
    iter 85 698445586 = 1 ∧ iter 120 6286010273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698445586 ↔ P 6286010273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 698445586 ≠ iter k 6286010273 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 592: u = 1187 + 592*4096 = 2426019, B = 1397387026, arrivals 140/216. -/
theorem cell11_arrivals :
    iter 140 1397387026 = 1 ∧ iter 216 12576483233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1397387026 ↔ P 12576483233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 215, value 2. -/
theorem cell11_meet : iter 215 1397387026 = iter 215 12576483233 := by
  decide +kernel
/-- Cell 12 at j = 592: u = 7331 + 592*8192 = 4856995, B = 2797629202, arrivals 179/206. -/
theorem cell12_arrivals :
    iter 179 2797629202 = 1 ∧ iter 206 25178662817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2797629202 ↔ P 25178662817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2797629202 ≠ iter k 25178662817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 592: u = 3235 + 592*16384 = 9702563, B = 5588676370, arrivals 199/153. -/
theorem cell13_arrivals :
    iter 199 5588676370 = 1 ∧ iter 153 50298087329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5588676370 ↔ P 50298087329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 198, value 2. -/
theorem cell13_meet : iter 198 5588676370 = iter 198 50298087329 := by
  decide +kernel
/-- Cell 14 at j = 592: u = 11427 + 592*32768 = 19410083, B = 11180207890, arrivals 246/200. -/
theorem cell14_arrivals :
    iter 246 11180207890 = 1 ∧ iter 200 100621871009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11180207890 ↔ P 100621871009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 245, value 2. -/
theorem cell14_meet : iter 245 11180207890 = iter 245 100621871009 := by
  decide +kernel
/-- Cell 16 at j = 592: u = 27811 + 592*131072 = 77622435, B = 44710522642, arrivals 164/156. -/
theorem cell16_arrivals :
    iter 164 44710522642 = 1 ∧ iter 156 402394703777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44710522642 ↔ P 402394703777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 2. -/
theorem cell16_meet : iter 163 44710522642 = iter 163 402394703777 := by
  decide +kernel
/-- Cell 17 at j = 592: u = 224419 + 592*262144 = 155413667, B = 89518272274, arrivals 184/184. -/
theorem cell17_arrivals :
    iter 184 89518272274 = 1 ∧ iter 184 805664450465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89518272274 ↔ P 805664450465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 124, value 182. -/
theorem cell17_meet : iter 124 89518272274 = iter 124 805664450465 := by
  decide +kernel
/-- Cell 18 at j = 592: u = 93347 + 592*524288 = 310471843, B = 178831781650, arrivals 158/158. -/
theorem cell18_arrivals :
    iter 158 178831781650 = 1 ∧ iter 158 1609486034849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178831781650 ↔ P 1609486034849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 131, value 18272. -/
theorem cell18_meet : iter 131 178831781650 = iter 131 1609486034849 := by
  decide +kernel
/-- Cell 28 at j = 592: u = 409824419 + 592*452984832 = 268576844963, B = 154700262698770, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 154700262698770 = 1 ∧ iter 179 1392302364288929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154700262698770 ↔ P 1392302364288929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 112, value 5197574. -/
theorem cell28_meet : iter 112 154700262698770 = iter 112 1392302364288929 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 592: [0, 2, 3, 6, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 682066 ≠ iter k 6138593 ∧
    iter k 2732050 ≠ iter k 24588449 ∧
    iter k 5462290 ≠ iter k 49160609 ∧
    iter k 43704082 ≠ iter k 393336737 ∧
    iter k 349564690 ≠ iter k 3146082209 ∧
    iter k 698445586 ≠ iter k 6286010273 ∧
    iter k 2797629202 ≠ iter k 25178662817 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ592

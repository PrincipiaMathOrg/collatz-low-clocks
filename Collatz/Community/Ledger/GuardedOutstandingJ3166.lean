set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3166.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3166, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3166 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3166.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3166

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










/-- Cell 0 at j = 3166: u = 0 + 3166*2 = 6332, B = 3647314, arrivals 114/125. -/
theorem cell0_arrivals :
    iter 114 3647314 = 1 ∧ iter 125 32825825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3647314 ↔ P 32825825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3647314 ≠ iter k 32825825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3166: u = 1 + 3166*4 = 12665, B = 7295122, arrivals 88/61. -/
theorem cell1_arrivals :
    iter 88 7295122 = 1 ∧ iter 61 65656097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7295122 ↔ P 65656097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7295122 ≠ iter k 65656097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3166: u = 7 + 3166*8 = 25335, B = 14593042, arrivals 97/246. -/
theorem cell2_arrivals :
    iter 97 14593042 = 1 ∧ iter 246 131337377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14593042 ↔ P 131337377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14593042 ≠ iter k 131337377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3166: u = 11 + 3166*16 = 50667, B = 29184274, arrivals 98/82. -/
theorem cell3_arrivals :
    iter 98 29184274 = 1 ∧ iter 82 262658465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29184274 ↔ P 262658465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 97, value 2. -/
theorem cell3_meet : iter 97 29184274 = iter 97 262658465 := by
  decide +kernel
/-- Cell 4 at j = 3166: u = 19 + 3166*32 = 101331, B = 58366738, arrivals 186/129. -/
theorem cell4_arrivals :
    iter 186 58366738 = 1 ∧ iter 129 525300641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58366738 ↔ P 525300641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58366738 ≠ iter k 525300641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3166: u = 3 + 3166*64 = 202627, B = 116713234, arrivals 119/157. -/
theorem cell5_arrivals :
    iter 119 116713234 = 1 ∧ iter 157 1050419105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116713234 ↔ P 1050419105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 116713234 = iter 156 1050419105 := by
  decide +kernel
/-- Cell 6 at j = 3166: u = 99 + 3166*128 = 405347, B = 233479954, arrivals 101/123. -/
theorem cell6_arrivals :
    iter 101 233479954 = 1 ∧ iter 123 2101319585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233479954 ↔ P 2101319585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 122, value 2. -/
theorem cell6_meet : iter 122 233479954 = iter 122 2101319585 := by
  decide +kernel
/-- Cell 7 at j = 3166: u = 35 + 3166*256 = 810531, B = 466865938, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 466865938 = 1 ∧ iter 132 4201793441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466865938 ↔ P 4201793441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 40, value 164504. -/
theorem cell7_meet : iter 40 466865938 = iter 40 4201793441 := by
  decide +kernel
/-- Cell 8 at j = 3166: u = 419 + 3166*512 = 1621411, B = 933932818, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 933932818 = 1 ∧ iter 133 8405395361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933932818 ↔ P 8405395361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 105186080. -/
theorem cell8_meet : iter 19 933932818 = iter 19 8405395361 := by
  decide +kernel
/-- Cell 9 at j = 3166: u = 675 + 3166*1024 = 3242659, B = 1867771666, arrivals 153/169. -/
theorem cell9_arrivals :
    iter 153 1867771666 = 1 ∧ iter 169 16809944993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1867771666 ↔ P 16809944993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 1867771666 = iter 168 16809944993 := by
  decide +kernel
/-- Cell 10 at j = 3166: u = 163 + 3166*2048 = 6484131, B = 3734859538, arrivals 154/200. -/
theorem cell10_arrivals :
    iter 154 3734859538 = 1 ∧ iter 200 33613735841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3734859538 ↔ P 33613735841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 3734859538 = iter 199 33613735841 := by
  decide +kernel
/-- Cell 11 at j = 3166: u = 1187 + 3166*4096 = 12969123, B = 7470214930, arrivals 71/71. -/
theorem cell11_arrivals :
    iter 71 7470214930 = 1 ∧ iter 71 67231934369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7470214930 ↔ P 67231934369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 59157290. -/
theorem cell11_meet : iter 26 7470214930 = iter 26 67231934369 := by
  decide +kernel
/-- Cell 12 at j = 3166: u = 7331 + 3166*8192 = 25943203, B = 14943285010, arrivals 72/156. -/
theorem cell12_arrivals :
    iter 72 14943285010 = 1 ∧ iter 156 134489565089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14943285010 ↔ P 134489565089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 14943285010 = iter 155 134489565089 := by
  decide +kernel
/-- Cell 13 at j = 3166: u = 3235 + 3166*16384 = 51874979, B = 29879987986, arrivals 127/268. -/
theorem cell13_arrivals :
    iter 127 29879987986 = 1 ∧ iter 268 268919891873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29879987986 ↔ P 268919891873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29879987986 ≠ iter k 268919891873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3166: u = 11427 + 3166*32768 = 103754915, B = 59762831122, arrivals 128/131. -/
theorem cell14_arrivals :
    iter 128 59762831122 = 1 ∧ iter 131 537865480097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59762831122 ↔ P 537865480097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59762831122 ≠ iter k 537865480097 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3166: u = 27811 + 3166*131072 = 415001763, B = 239041015570, arrivals 160/149. -/
theorem cell16_arrivals :
    iter 160 239041015570 = 1 ∧ iter 149 2151369140129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239041015570 ↔ P 2151369140129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 239041015570 ≠ iter k 2151369140129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3166: u = 224419 + 3166*262144 = 830172323, B = 478179258130, arrivals 145/199. -/
theorem cell17_arrivals :
    iter 145 478179258130 = 1 ∧ iter 199 4303613323169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478179258130 ↔ P 4303613323169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 478179258130 = iter 198 4303613323169 := by
  decide +kernel
/-- Cell 18 at j = 3166: u = 93347 + 3166*524288 = 1659989155, B = 956153753362, arrivals 162/216. -/
theorem cell18_arrivals :
    iter 162 956153753362 = 1 ∧ iter 216 8605383780257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956153753362 ↔ P 8605383780257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 956153753362 = iter 215 8605383780257 := by
  decide +kernel
/-- Cell 28 at j = 3166: u = 409824419 + 3166*452984832 = 1434559802531, B = 826306446257938, arrivals 278/278. -/
theorem cell28_arrivals :
    iter 278 826306446257938 = 1 ∧ iter 278 7436758016321441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826306446257938 ↔ P 7436758016321441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 107, value 3655901. -/
theorem cell28_meet : iter 107 826306446257938 = iter 107 7436758016321441 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3166: [0, 1, 2, 4, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3647314 ≠ iter k 32825825 ∧
    iter k 7295122 ≠ iter k 65656097 ∧
    iter k 14593042 ≠ iter k 131337377 ∧
    iter k 58366738 ≠ iter k 525300641 ∧
    iter k 29879987986 ≠ iter k 268919891873 ∧
    iter k 59762831122 ≠ iter k 537865480097 ∧
    iter k 239041015570 ≠ iter k 2151369140129 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3166

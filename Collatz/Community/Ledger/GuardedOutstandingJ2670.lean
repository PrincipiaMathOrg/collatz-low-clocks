set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2670.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2670, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2670 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2670.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2670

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










/-- Cell 0 at j = 2670: u = 0 + 2670*2 = 5340, B = 3075922, arrivals 147/55. -/
theorem cell0_arrivals :
    iter 147 3075922 = 1 ∧ iter 55 27683297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3075922 ↔ P 27683297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 3075922 = iter 146 27683297 := by
  decide +kernel
/-- Cell 1 at j = 2670: u = 1 + 2670*4 = 10681, B = 6152338, arrivals 140/140. -/
theorem cell1_arrivals :
    iter 140 6152338 = 1 ∧ iter 140 55371041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6152338 ↔ P 55371041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 92495. -/
theorem cell1_meet : iter 33 6152338 = iter 33 55371041 := by
  decide +kernel
/-- Cell 2 at j = 2670: u = 7 + 2670*8 = 21367, B = 12307474, arrivals 130/187. -/
theorem cell2_arrivals :
    iter 130 12307474 = 1 ∧ iter 187 110767265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12307474 ↔ P 110767265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12307474 ≠ iter k 110767265 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2670: u = 11 + 2670*16 = 42731, B = 24613138, arrivals 142/123. -/
theorem cell3_arrivals :
    iter 142 24613138 = 1 ∧ iter 123 221518241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24613138 ↔ P 221518241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24613138 ≠ iter k 221518241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2670: u = 19 + 2670*32 = 85459, B = 49224466, arrivals 124/132. -/
theorem cell4_arrivals :
    iter 124 49224466 = 1 ∧ iter 132 443020193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49224466 ↔ P 443020193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 49224466 = iter 131 443020193 := by
  decide +kernel
/-- Cell 5 at j = 2670: u = 3 + 2670*64 = 170883, B = 98428690, arrivals 87/160. -/
theorem cell5_arrivals :
    iter 87 98428690 = 1 ∧ iter 160 885858209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98428690 ↔ P 885858209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 98428690 ≠ iter k 885858209 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2670: u = 99 + 2670*128 = 341859, B = 196910866, arrivals 88/145. -/
theorem cell6_arrivals :
    iter 88 196910866 = 1 ∧ iter 145 1772197793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196910866 ↔ P 1772197793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 196910866 ≠ iter k 1772197793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2670: u = 35 + 2670*256 = 683555, B = 393727762, arrivals 78/154. -/
theorem cell7_arrivals :
    iter 78 393727762 = 1 ∧ iter 154 3543549857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393727762 ↔ P 3543549857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 393727762 = iter 153 3543549857 := by
  decide +kernel
/-- Cell 8 at j = 2670: u = 419 + 2670*512 = 1367459, B = 787656466, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 787656466 = 1 ∧ iter 117 7088908193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787656466 ↔ P 7088908193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 88711409. -/
theorem cell8_meet : iter 19 787656466 = iter 19 7088908193 := by
  decide +kernel
/-- Cell 9 at j = 2670: u = 675 + 2670*1024 = 2734755, B = 1575218962, arrivals 137/118. -/
theorem cell9_arrivals :
    iter 137 1575218962 = 1 ∧ iter 118 14176970657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1575218962 ↔ P 14176970657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1575218962 ≠ iter k 14176970657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2670: u = 163 + 2670*2048 = 5468323, B = 3149754130, arrivals 81/133. -/
theorem cell10_arrivals :
    iter 81 3149754130 = 1 ∧ iter 133 28347787169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3149754130 ↔ P 28347787169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 3149754130 = iter 132 28347787169 := by
  decide +kernel
/-- Cell 11 at j = 2670: u = 1187 + 2670*4096 = 10937507, B = 6300004114, arrivals 82/134. -/
theorem cell11_arrivals :
    iter 82 6300004114 = 1 ∧ iter 134 56700037025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6300004114 ↔ P 56700037025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 133, value 2. -/
theorem cell11_meet : iter 133 6300004114 = iter 133 56700037025 := by
  decide +kernel
/-- Cell 12 at j = 2670: u = 7331 + 2670*8192 = 21879971, B = 12602863378, arrivals 151/151. -/
theorem cell12_arrivals :
    iter 151 12602863378 = 1 ∧ iter 151 113425770401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12602863378 ↔ P 113425770401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 911. -/
theorem cell12_meet : iter 122 12602863378 = iter 122 113425770401 := by
  decide +kernel
/-- Cell 13 at j = 2670: u = 3235 + 2670*16384 = 43748515, B = 25199144722, arrivals 225/225. -/
theorem cell13_arrivals :
    iter 225 25199144722 = 1 ∧ iter 225 226792302497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25199144722 ↔ P 226792302497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 1370000. -/
theorem cell13_meet : iter 95 25199144722 = iter 95 226792302497 := by
  decide +kernel
/-- Cell 14 at j = 2670: u = 11427 + 2670*32768 = 87501987, B = 50401144594, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 50401144594 = 1 ∧ iter 153 453610301345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50401144594 ↔ P 453610301345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 68, value 316433. -/
theorem cell14_meet : iter 68 50401144594 = iter 68 453610301345 := by
  decide +kernel
/-- Cell 16 at j = 2670: u = 27811 + 2670*131072 = 349990051, B = 201594269458, arrivals 228/228. -/
theorem cell16_arrivals :
    iter 228 201594269458 = 1 ∧ iter 228 1814348425121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201594269458 ↔ P 1814348425121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 86, value 95033. -/
theorem cell16_meet : iter 86 201594269458 = iter 86 1814348425121 := by
  decide +kernel
/-- Cell 17 at j = 2670: u = 224419 + 2670*262144 = 700148899, B = 403285765906, arrivals 145/256. -/
theorem cell17_arrivals :
    iter 145 403285765906 = 1 ∧ iter 256 3629571893153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403285765906 ↔ P 3629571893153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 403285765906 ≠ iter k 3629571893153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2670: u = 93347 + 2670*524288 = 1399942307, B = 806366768914, arrivals 138/314. -/
theorem cell18_arrivals :
    iter 138 806366768914 = 1 ∧ iter 314 7257300920225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806366768914 ↔ P 7257300920225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 313, value 2. -/
theorem cell18_meet : iter 313 806366768914 = iter 313 7257300920225 := by
  decide +kernel
/-- Cell 28 at j = 2670: u = 409824419 + 2670*452984832 = 1209879325859, B = 696890491694866, arrivals 151/151. -/
theorem cell28_arrivals :
    iter 151 696890491694866 = 1 ∧ iter 151 6272014425253793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696890491694866 ↔ P 6272014425253793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 91, value 10266122. -/
theorem cell28_meet : iter 91 696890491694866 = iter 91 6272014425253793 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2670: [2, 3, 5, 6, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12307474 ≠ iter k 110767265 ∧
    iter k 24613138 ≠ iter k 221518241 ∧
    iter k 98428690 ≠ iter k 885858209 ∧
    iter k 196910866 ≠ iter k 1772197793 ∧
    iter k 1575218962 ≠ iter k 14176970657 ∧
    iter k 403285765906 ≠ iter k 3629571893153 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2670

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1650.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1650, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1650 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1650.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1650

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










/-- Cell 0 at j = 1650: u = 0 + 1650*2 = 3300, B = 1900882, arrivals 102/102. -/
theorem cell0_arrivals :
    iter 102 1900882 = 1 ∧ iter 102 17107937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1900882 ↔ P 17107937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 46, value 22889. -/
theorem cell0_meet : iter 46 1900882 = iter 46 17107937 := by
  decide +kernel
/-- Cell 1 at j = 1650: u = 1 + 1650*4 = 6601, B = 3802258, arrivals 103/122. -/
theorem cell1_arrivals :
    iter 103 3802258 = 1 ∧ iter 122 34220321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3802258 ↔ P 34220321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3802258 ≠ iter k 34220321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1650: u = 7 + 1650*8 = 13207, B = 7607314, arrivals 58/161. -/
theorem cell2_arrivals :
    iter 58 7607314 = 1 ∧ iter 161 68465825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7607314 ↔ P 68465825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7607314 ≠ iter k 68465825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1650: u = 11 + 1650*16 = 26411, B = 15212818, arrivals 127/143. -/
theorem cell3_arrivals :
    iter 127 15212818 = 1 ∧ iter 143 136915361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15212818 ↔ P 136915361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 15212818 = iter 142 136915361 := by
  decide +kernel
/-- Cell 4 at j = 1650: u = 19 + 1650*32 = 52819, B = 30423826, arrivals 209/209. -/
theorem cell4_arrivals :
    iter 209 30423826 = 1 ∧ iter 209 273814433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30423826 ↔ P 273814433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 782399. -/
theorem cell4_meet : iter 56 30423826 = iter 56 273814433 := by
  decide +kernel
/-- Cell 5 at j = 1650: u = 3 + 1650*64 = 105603, B = 60827410, arrivals 107/164. -/
theorem cell5_arrivals :
    iter 107 60827410 = 1 ∧ iter 164 547446689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60827410 ↔ P 547446689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 60827410 ≠ iter k 547446689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1650: u = 99 + 1650*128 = 211299, B = 121708306, arrivals 146/146. -/
theorem cell6_arrivals :
    iter 146 121708306 = 1 ∧ iter 146 1095374753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121708306 ↔ P 1095374753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 91, value 35291. -/
theorem cell6_meet : iter 91 121708306 = iter 91 1095374753 := by
  decide +kernel
/-- Cell 7 at j = 1650: u = 35 + 1650*256 = 422435, B = 243322642, arrivals 166/166. -/
theorem cell7_arrivals :
    iter 166 243322642 = 1 ∧ iter 166 2189903777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243322642 ↔ P 2189903777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 6503267. -/
theorem cell7_meet : iter 29 243322642 = iter 29 2189903777 := by
  decide +kernel
/-- Cell 8 at j = 1650: u = 419 + 1650*512 = 845219, B = 486846226, arrivals 129/129. -/
theorem cell8_arrivals :
    iter 129 486846226 = 1 ∧ iter 129 4381616033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486846226 ↔ P 4381616033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 82248068. -/
theorem cell8_meet : iter 20 486846226 = iter 20 4381616033 := by
  decide +kernel
/-- Cell 9 at j = 1650: u = 675 + 1650*1024 = 1690275, B = 973598482, arrivals 168/149. -/
theorem cell9_arrivals :
    iter 168 973598482 = 1 ∧ iter 149 8762386337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973598482 ↔ P 8762386337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 973598482 ≠ iter k 8762386337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1650: u = 163 + 1650*2048 = 3379363, B = 1946513170, arrivals 207/180. -/
theorem cell10_arrivals :
    iter 207 1946513170 = 1 ∧ iter 180 17518618529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1946513170 ↔ P 17518618529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1946513170 ≠ iter k 17518618529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1650: u = 1187 + 1650*4096 = 6759587, B = 3893522194, arrivals 105/151. -/
theorem cell11_arrivals :
    iter 105 3893522194 = 1 ∧ iter 151 35041699745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3893522194 ↔ P 35041699745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 3893522194 = iter 150 35041699745 := by
  decide +kernel
/-- Cell 12 at j = 1650: u = 7331 + 1650*8192 = 13524131, B = 7789899538, arrivals 152/171. -/
theorem cell12_arrivals :
    iter 152 7789899538 = 1 ∧ iter 171 70109095841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7789899538 ↔ P 70109095841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7789899538 ≠ iter k 70109095841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1650: u = 3235 + 1650*16384 = 27036835, B = 15573217042, arrivals 172/172. -/
theorem cell13_arrivals :
    iter 172 15573217042 = 1 ∧ iter 172 140158953377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15573217042 ↔ P 140158953377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 31, value 104056040. -/
theorem cell13_meet : iter 31 15573217042 = iter 31 140158953377 := by
  decide +kernel
/-- Cell 14 at j = 1650: u = 11427 + 1650*32768 = 54078627, B = 31149289234, arrivals 211/173. -/
theorem cell14_arrivals :
    iter 211 31149289234 = 1 ∧ iter 173 280343603105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31149289234 ↔ P 280343603105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 210, value 2. -/
theorem cell14_meet : iter 210 31149289234 = iter 210 280343603105 := by
  decide +kernel
/-- Cell 16 at j = 1650: u = 27811 + 1650*131072 = 216296611, B = 124586848018, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 124586848018 = 1 ∧ iter 156 1121281632161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124586848018 ↔ P 1121281632161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 146, value 11. -/
theorem cell16_meet : iter 146 124586848018 = iter 146 1121281632161 := by
  decide +kernel
/-- Cell 17 at j = 1650: u = 224419 + 1650*262144 = 432762019, B = 249270923026, arrivals 176/222. -/
theorem cell17_arrivals :
    iter 176 249270923026 = 1 ∧ iter 222 2243438307233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249270923026 ↔ P 2243438307233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 249270923026 = iter 221 2243438307233 := by
  decide +kernel
/-- Cell 18 at j = 1650: u = 93347 + 1650*524288 = 865168547, B = 498337083154, arrivals 256/204. -/
theorem cell18_arrivals :
    iter 256 498337083154 = 1 ∧ iter 204 4485033748385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498337083154 ↔ P 4485033748385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 255, value 2. -/
theorem cell18_meet : iter 255 498337083154 = iter 255 4485033748385 := by
  decide +kernel
/-- Cell 28 at j = 1650: u = 409824419 + 1650*452984832 = 747834797219, B = 430752843198226, arrivals 209/209. -/
theorem cell28_arrivals :
    iter 209 430752843198226 = 1 ∧ iter 209 3876775588784033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430752843198226 ↔ P 3876775588784033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 450730919. -/
theorem cell28_meet : iter 69 430752843198226 = iter 69 3876775588784033 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1650: [1, 2, 5, 9, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3802258 ≠ iter k 34220321 ∧
    iter k 7607314 ≠ iter k 68465825 ∧
    iter k 60827410 ≠ iter k 547446689 ∧
    iter k 973598482 ≠ iter k 8762386337 ∧
    iter k 1946513170 ≠ iter k 17518618529 ∧
    iter k 7789899538 ≠ iter k 70109095841 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1650

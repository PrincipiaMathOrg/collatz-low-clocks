set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3864.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3864, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3864 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3864.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3864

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










/-- Cell 0 at j = 3864: u = 0 + 3864*2 = 7728, B = 4451410, arrivals 95/127. -/
theorem cell0_arrivals :
    iter 95 4451410 = 1 ∧ iter 127 40062689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4451410 ↔ P 40062689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4451410 = iter 126 40062689 := by
  decide +kernel
/-- Cell 1 at j = 3864: u = 1 + 3864*4 = 15457, B = 8903314, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 8903314 = 1 ∧ iter 82 80129825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8903314 ↔ P 80129825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 564050. -/
theorem cell1_meet : iter 23 8903314 = iter 23 80129825 := by
  decide +kernel
/-- Cell 2 at j = 3864: u = 7 + 3864*8 = 30919, B = 17809426, arrivals 67/121. -/
theorem cell2_arrivals :
    iter 67 17809426 = 1 ∧ iter 121 160284833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17809426 ↔ P 160284833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 17809426 = iter 120 160284833 := by
  decide +kernel
/-- Cell 3 at j = 3864: u = 11 + 3864*16 = 61835, B = 35617042, arrivals 130/168. -/
theorem cell3_arrivals :
    iter 130 35617042 = 1 ∧ iter 168 320553377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35617042 ↔ P 320553377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 35617042 = iter 167 320553377 := by
  decide +kernel
/-- Cell 4 at j = 3864: u = 19 + 3864*32 = 123667, B = 71232274, arrivals 142/115. -/
theorem cell4_arrivals :
    iter 142 71232274 = 1 ∧ iter 115 641090465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71232274 ↔ P 641090465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71232274 ≠ iter k 641090465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3864: u = 3 + 3864*64 = 247299, B = 142444306, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 142444306 = 1 ∧ iter 100 1281998753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142444306 ↔ P 1281998753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 40609046. -/
theorem cell5_meet : iter 24 142444306 = iter 24 1281998753 := by
  decide +kernel
/-- Cell 6 at j = 3864: u = 99 + 3864*128 = 494691, B = 284942098, arrivals 125/101. -/
theorem cell6_arrivals :
    iter 125 284942098 = 1 ∧ iter 101 2564478881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284942098 ↔ P 2564478881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 284942098 = iter 124 2564478881 := by
  decide +kernel
/-- Cell 7 at j = 3864: u = 35 + 3864*256 = 989219, B = 569790226, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 569790226 = 1 ∧ iter 134 5128112033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569790226 ↔ P 5128112033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57043361. -/
theorem cell7_meet : iter 16 569790226 = iter 16 5128112033 := by
  decide +kernel
/-- Cell 8 at j = 3864: u = 419 + 3864*512 = 1978787, B = 1139781394, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 1139781394 = 1 ∧ iter 192 10258032545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139781394 ↔ P 10258032545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 85580129. -/
theorem cell8_meet : iter 18 1139781394 = iter 18 10258032545 := by
  decide +kernel
/-- Cell 9 at j = 3864: u = 675 + 3864*1024 = 3957411, B = 2279468818, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 2279468818 = 1 ∧ iter 147 20515219361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2279468818 ↔ P 20515219361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 36102629. -/
theorem cell9_meet : iter 25 2279468818 = iter 25 20515219361 := by
  decide +kernel
/-- Cell 10 at j = 3864: u = 163 + 3864*2048 = 7913635, B = 4558253842, arrivals 129/205. -/
theorem cell10_arrivals :
    iter 129 4558253842 = 1 ∧ iter 205 41024284577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4558253842 ↔ P 41024284577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 4558253842 = iter 204 41024284577 := by
  decide +kernel
/-- Cell 11 at j = 3864: u = 1187 + 3864*4096 = 15828131, B = 9117003538, arrivals 92/176. -/
theorem cell11_arrivals :
    iter 92 9117003538 = 1 ∧ iter 176 82053031841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9117003538 ↔ P 82053031841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9117003538 = iter 175 82053031841 := by
  decide +kernel
/-- Cell 12 at j = 3864: u = 7331 + 3864*8192 = 31661219, B = 18236862226, arrivals 161/139. -/
theorem cell12_arrivals :
    iter 161 18236862226 = 1 ∧ iter 139 164131760033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18236862226 ↔ P 164131760033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 18236862226 = iter 160 164131760033 := by
  decide +kernel
/-- Cell 13 at j = 3864: u = 3235 + 3864*16384 = 63311011, B = 36467142418, arrivals 143/235. -/
theorem cell13_arrivals :
    iter 143 36467142418 = 1 ∧ iter 235 328204281761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36467142418 ↔ P 328204281761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 36467142418 = iter 234 328204281761 := by
  decide +kernel
/-- Cell 14 at j = 3864: u = 11427 + 3864*32768 = 126626979, B = 72937139986, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 72937139986 = 1 ∧ iter 141 656434259873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72937139986 ↔ P 656434259873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 119, value 173. -/
theorem cell14_meet : iter 119 72937139986 = iter 119 656434259873 := by
  decide +kernel
/-- Cell 16 at j = 3864: u = 27811 + 3864*131072 = 506490019, B = 291738251026, arrivals 127/111. -/
theorem cell16_arrivals :
    iter 127 291738251026 = 1 ∧ iter 111 2625644259233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291738251026 ↔ P 2625644259233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 126, value 2. -/
theorem cell16_meet : iter 126 291738251026 = iter 126 2625644259233 := by
  decide +kernel
/-- Cell 17 at j = 3864: u = 224419 + 3864*262144 = 1013148835, B = 583573729042, arrivals 144/144. -/
theorem cell17_arrivals :
    iter 144 583573729042 = 1 ∧ iter 144 5252163561377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583573729042 ↔ P 5252163561377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 87, value 1237943. -/
theorem cell17_meet : iter 87 583573729042 = iter 87 5252163561377 := by
  decide +kernel
/-- Cell 18 at j = 3864: u = 93347 + 3864*524288 = 2025942179, B = 1166942695186, arrivals 202/202. -/
theorem cell18_arrivals :
    iter 202 1166942695186 = 1 ∧ iter 202 10502484256673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166942695186 ↔ P 10502484256673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 124, value 776. -/
theorem cell18_meet : iter 124 1166942695186 = iter 124 10502484256673 := by
  decide +kernel
/-- Cell 28 at j = 3864: u = 409824419 + 3864*452984832 = 1750743215267, B = 1008428091993874, arrivals 237/150. -/
theorem cell28_arrivals :
    iter 237 1008428091993874 = 1 ∧ iter 150 9075852827944865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008428091993874 ↔ P 9075852827944865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1008428091993874 ≠ iter k 9075852827944865 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 2 opposite-parity cells at j = 3864: [4, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 71232274 ≠ iter k 641090465 ∧
    iter k 1008428091993874 ≠ iter k 9075852827944865 :=
  ⟨cell4_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3864

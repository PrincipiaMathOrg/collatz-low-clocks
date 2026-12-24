set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1541.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1541, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1541 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1541.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1541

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










/-- Cell 0 at j = 1541: u = 0 + 1541*2 = 3082, B = 1775314, arrivals 143/165. -/
theorem cell0_arrivals :
    iter 143 1775314 = 1 ∧ iter 165 15977825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1775314 ↔ P 15977825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 1775314 = iter 164 15977825 := by
  decide +kernel
/-- Cell 1 at j = 1541: u = 1 + 1541*4 = 6165, B = 3551122, arrivals 125/125. -/
theorem cell1_arrivals :
    iter 125 3551122 = 1 ∧ iter 125 31960097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3551122 ↔ P 31960097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 2225. -/
theorem cell1_meet : iter 36 3551122 = iter 36 31960097 := by
  decide +kernel
/-- Cell 2 at j = 1541: u = 7 + 1541*8 = 12335, B = 7105042, arrivals 83/145. -/
theorem cell2_arrivals :
    iter 83 7105042 = 1 ∧ iter 145 63945377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7105042 ↔ P 63945377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 7105042 = iter 144 63945377 := by
  decide +kernel
/-- Cell 3 at j = 1541: u = 11 + 1541*16 = 24667, B = 14208274, arrivals 116/168. -/
theorem cell3_arrivals :
    iter 116 14208274 = 1 ∧ iter 168 127874465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14208274 ↔ P 127874465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 14208274 = iter 167 127874465 := by
  decide +kernel
/-- Cell 4 at j = 1541: u = 19 + 1541*32 = 49331, B = 28414738, arrivals 101/101. -/
theorem cell4_arrivals :
    iter 101 28414738 = 1 ∧ iter 101 255732641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28414738 ↔ P 255732641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 83, value 965. -/
theorem cell4_meet : iter 83 28414738 = iter 83 255732641 := by
  decide +kernel
/-- Cell 5 at j = 1541: u = 3 + 1541*64 = 98627, B = 56809234, arrivals 102/137. -/
theorem cell5_arrivals :
    iter 102 56809234 = 1 ∧ iter 137 511283105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56809234 ↔ P 511283105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 56809234 ≠ iter k 511283105 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1541: u = 99 + 1541*128 = 197347, B = 113671954, arrivals 130/195. -/
theorem cell6_arrivals :
    iter 130 113671954 = 1 ∧ iter 195 1023047585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113671954 ↔ P 1023047585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 113671954 ≠ iter k 1023047585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1541: u = 35 + 1541*256 = 394531, B = 227249938, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 227249938 = 1 ∧ iter 158 2045249441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227249938 ↔ P 2045249441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 8098256. -/
theorem cell7_meet : iter 27 227249938 = iter 27 2045249441 := by
  decide +kernel
/-- Cell 8 at j = 1541: u = 419 + 1541*512 = 789411, B = 454700818, arrivals 151/132. -/
theorem cell8_arrivals :
    iter 151 454700818 = 1 ∧ iter 132 4092307361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454700818 ↔ P 4092307361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 454700818 ≠ iter k 4092307361 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1541: u = 675 + 1541*1024 = 1578659, B = 909307666, arrivals 90/106. -/
theorem cell9_arrivals :
    iter 90 909307666 = 1 ∧ iter 106 8183768993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909307666 ↔ P 8183768993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 105, value 2. -/
theorem cell9_meet : iter 105 909307666 = iter 105 8183768993 := by
  decide +kernel
/-- Cell 10 at j = 1541: u = 163 + 1541*2048 = 3156131, B = 1817931538, arrivals 91/161. -/
theorem cell10_arrivals :
    iter 91 1817931538 = 1 ∧ iter 161 16361383841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1817931538 ↔ P 16361383841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 160, value 2. -/
theorem cell10_meet : iter 160 1817931538 = iter 160 16361383841 := by
  decide +kernel
/-- Cell 11 at j = 1541: u = 1187 + 1541*4096 = 6313123, B = 3636358930, arrivals 92/181. -/
theorem cell11_arrivals :
    iter 92 3636358930 = 1 ∧ iter 181 32727230369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3636358930 ↔ P 32727230369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3636358930 ≠ iter k 32727230369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1541: u = 7331 + 1541*8192 = 12631203, B = 7275573010, arrivals 93/201. -/
theorem cell12_arrivals :
    iter 93 7275573010 = 1 ∧ iter 201 65480157089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7275573010 ↔ P 65480157089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 200, value 2. -/
theorem cell12_meet : iter 200 7275573010 = iter 200 65480157089 := by
  decide +kernel
/-- Cell 13 at j = 1541: u = 3235 + 1541*16384 = 25250979, B = 14544563986, arrivals 156/145. -/
theorem cell13_arrivals :
    iter 156 14544563986 = 1 ∧ iter 145 130901075873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14544563986 ↔ P 130901075873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14544563986 ≠ iter k 130901075873 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1541: u = 11427 + 1541*32768 = 50506915, B = 29091983122, arrivals 184/165. -/
theorem cell14_arrivals :
    iter 184 29091983122 = 1 ∧ iter 165 261827848097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29091983122 ↔ P 261827848097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29091983122 ≠ iter k 261827848097 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1541: u = 27811 + 1541*131072 = 202009763, B = 116357623570, arrivals 159/140. -/
theorem cell16_arrivals :
    iter 159 116357623570 = 1 ∧ iter 140 1047218612129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116357623570 ↔ P 1047218612129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 116357623570 ≠ iter k 1047218612129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1541: u = 224419 + 1541*262144 = 404188323, B = 232812474130, arrivals 168/149. -/
theorem cell17_arrivals :
    iter 168 232812474130 = 1 ∧ iter 149 2095312267169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232812474130 ↔ P 2095312267169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 232812474130 ≠ iter k 2095312267169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1541: u = 93347 + 1541*524288 = 808021155, B = 465420185362, arrivals 180/180. -/
theorem cell18_arrivals :
    iter 180 465420185362 = 1 ∧ iter 180 4188781668257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465420185362 ↔ P 4188781668257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 9861875. -/
theorem cell18_meet : iter 71 465420185362 = iter 71 4188781668257 := by
  decide +kernel
/-- Cell 28 at j = 1541: u = 409824419 + 1541*452984832 = 698459450531, B = 402312643505938, arrivals 277/277. -/
theorem cell28_arrivals :
    iter 277 402312643505938 = 1 ∧ iter 277 3620813791553441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402312643505938 ↔ P 3620813791553441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 23626271450. -/
theorem cell28_meet : iter 41 402312643505938 = iter 41 3620813791553441 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1541: [5, 6, 8, 11, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 56809234 ≠ iter k 511283105 ∧
    iter k 113671954 ≠ iter k 1023047585 ∧
    iter k 454700818 ≠ iter k 4092307361 ∧
    iter k 3636358930 ≠ iter k 32727230369 ∧
    iter k 14544563986 ≠ iter k 130901075873 ∧
    iter k 29091983122 ≠ iter k 261827848097 ∧
    iter k 116357623570 ≠ iter k 1047218612129 ∧
    iter k 232812474130 ≠ iter k 2095312267169 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1541

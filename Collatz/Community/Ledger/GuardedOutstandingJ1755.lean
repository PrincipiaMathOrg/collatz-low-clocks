set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1755.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1755, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1755 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1755.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1755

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










/-- Cell 0 at j = 1755: u = 0 + 1755*2 = 3510, B = 2021842, arrivals 59/83. -/
theorem cell0_arrivals :
    iter 59 2021842 = 1 ∧ iter 83 18196577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2021842 ↔ P 18196577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 82, value 2. -/
theorem cell0_meet : iter 82 2021842 = iter 82 18196577 := by
  decide +kernel
/-- Cell 1 at j = 1755: u = 1 + 1755*4 = 7021, B = 4044178, arrivals 65/122. -/
theorem cell1_arrivals :
    iter 65 4044178 = 1 ∧ iter 122 36397601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4044178 ↔ P 36397601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4044178 ≠ iter k 36397601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1755: u = 7 + 1755*8 = 14047, B = 8091154, arrivals 142/93. -/
theorem cell2_arrivals :
    iter 142 8091154 = 1 ∧ iter 93 72820385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8091154 ↔ P 72820385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8091154 ≠ iter k 72820385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1755: u = 11 + 1755*16 = 28091, B = 16180498, arrivals 189/143. -/
theorem cell3_arrivals :
    iter 189 16180498 = 1 ∧ iter 143 145624481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16180498 ↔ P 145624481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 188, value 2. -/
theorem cell3_meet : iter 188 16180498 = iter 188 145624481 := by
  decide +kernel
/-- Cell 4 at j = 1755: u = 19 + 1755*32 = 56179, B = 32359186, arrivals 95/163. -/
theorem cell4_arrivals :
    iter 95 32359186 = 1 ∧ iter 163 291232673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32359186 ↔ P 291232673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 162, value 2. -/
theorem cell4_meet : iter 162 32359186 = iter 162 291232673 := by
  decide +kernel
/-- Cell 5 at j = 1755: u = 3 + 1755*64 = 112323, B = 64698130, arrivals 148/148. -/
theorem cell5_arrivals :
    iter 148 64698130 = 1 ∧ iter 148 582283169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64698130 ↔ P 582283169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 86, value 600311. -/
theorem cell5_meet : iter 86 64698130 = iter 86 582283169 := by
  decide +kernel
/-- Cell 6 at j = 1755: u = 99 + 1755*128 = 224739, B = 129449746, arrivals 173/173. -/
theorem cell6_arrivals :
    iter 173 129449746 = 1 ∧ iter 173 1165047713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129449746 ↔ P 1165047713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 49, value 15781484. -/
theorem cell6_meet : iter 49 129449746 = iter 49 1165047713 := by
  decide +kernel
/-- Cell 7 at j = 1755: u = 35 + 1755*256 = 449315, B = 258805522, arrivals 166/166. -/
theorem cell7_arrivals :
    iter 166 258805522 = 1 ∧ iter 166 2329249697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258805522 ↔ P 2329249697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 295128542. -/
theorem cell7_meet : iter 22 258805522 = iter 22 2329249697 := by
  decide +kernel
/-- Cell 8 at j = 1755: u = 419 + 1755*512 = 898979, B = 517811986, arrivals 148/175. -/
theorem cell8_arrivals :
    iter 148 517811986 = 1 ∧ iter 175 4660307873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517811986 ↔ P 4660307873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 517811986 ≠ iter k 4660307873 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1755: u = 675 + 1755*1024 = 1797795, B = 1035530002, arrivals 68/241. -/
theorem cell9_arrivals :
    iter 68 1035530002 = 1 ∧ iter 241 9319770017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035530002 ↔ P 9319770017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1035530002 ≠ iter k 9319770017 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1755: u = 163 + 1755*2048 = 3594403, B = 2070376210, arrivals 104/104. -/
theorem cell10_arrivals :
    iter 104 2070376210 = 1 ∧ iter 104 18633385889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2070376210 ↔ P 18633385889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 81, value 31232. -/
theorem cell10_meet : iter 81 2070376210 = iter 81 18633385889 := by
  decide +kernel
/-- Cell 11 at j = 1755: u = 1187 + 1755*4096 = 7189667, B = 4141248274, arrivals 197/197. -/
theorem cell11_arrivals :
    iter 197 4141248274 = 1 ∧ iter 197 37271234465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4141248274 ↔ P 37271234465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 41506058. -/
theorem cell11_meet : iter 32 4141248274 = iter 32 37271234465 := by
  decide +kernel
/-- Cell 12 at j = 1755: u = 7331 + 1755*8192 = 14384291, B = 8285351698, arrivals 190/244. -/
theorem cell12_arrivals :
    iter 190 8285351698 = 1 ∧ iter 244 74568165281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8285351698 ↔ P 74568165281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 243, value 2. -/
theorem cell12_meet : iter 243 8285351698 = iter 243 74568165281 := by
  decide +kernel
/-- Cell 13 at j = 1755: u = 3235 + 1755*16384 = 28757155, B = 16564121362, arrivals 107/240. -/
theorem cell13_arrivals :
    iter 107 16564121362 = 1 ∧ iter 240 149077092257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16564121362 ↔ P 149077092257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16564121362 ≠ iter k 149077092257 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1755: u = 11427 + 1755*32768 = 57519267, B = 33131097874, arrivals 265/135. -/
theorem cell14_arrivals :
    iter 265 33131097874 = 1 ∧ iter 135 298179880865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33131097874 ↔ P 298179880865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 264, value 2. -/
theorem cell14_meet : iter 264 33131097874 = iter 264 298179880865 := by
  decide +kernel
/-- Cell 16 at j = 1755: u = 27811 + 1755*131072 = 230059171, B = 132514082578, arrivals 183/183. -/
theorem cell16_arrivals :
    iter 183 132514082578 = 1 ∧ iter 183 1192626743201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132514082578 ↔ P 1192626743201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 262347671. -/
theorem cell16_meet : iter 28 132514082578 = iter 28 1192626743201 := by
  decide +kernel
/-- Cell 17 at j = 1755: u = 224419 + 1755*262144 = 460287139, B = 265125392146, arrivals 157/157. -/
theorem cell17_arrivals :
    iter 157 265125392146 = 1 ∧ iter 157 2386128529313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265125392146 ↔ P 2386128529313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 64, value 2959166. -/
theorem cell17_meet : iter 64 265125392146 = iter 64 2386128529313 := by
  decide +kernel
/-- Cell 18 at j = 1755: u = 93347 + 1755*524288 = 920218787, B = 530046021394, arrivals 185/177. -/
theorem cell18_arrivals :
    iter 185 530046021394 = 1 ∧ iter 177 4770414192545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530046021394 ↔ P 4770414192545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 184, value 2. -/
theorem cell18_meet : iter 184 530046021394 = iter 184 4770414192545 := by
  decide +kernel
/-- Cell 28 at j = 1755: u = 409824419 + 1755*452984832 = 795398204579, B = 458149365837586, arrivals 255/236. -/
theorem cell28_arrivals :
    iter 255 458149365837586 = 1 ∧ iter 236 4123344292538273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458149365837586 ↔ P 4123344292538273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 458149365837586 ≠ iter k 4123344292538273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1755: [1, 2, 8, 9, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4044178 ≠ iter k 36397601 ∧
    iter k 8091154 ≠ iter k 72820385 ∧
    iter k 517811986 ≠ iter k 4660307873 ∧
    iter k 1035530002 ≠ iter k 9319770017 ∧
    iter k 16564121362 ≠ iter k 149077092257 ∧
    iter k 458149365837586 ≠ iter k 4123344292538273 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1755

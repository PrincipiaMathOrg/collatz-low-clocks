set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3766.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3766, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3766 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3766.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3766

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










/-- Cell 0 at j = 3766: u = 0 + 3766*2 = 7532, B = 4338514, arrivals 49/138. -/
theorem cell0_arrivals :
    iter 49 4338514 = 1 ∧ iter 138 39046625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4338514 ↔ P 39046625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4338514 ≠ iter k 39046625 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3766: u = 1 + 3766*4 = 15065, B = 8677522, arrivals 150/150. -/
theorem cell1_arrivals :
    iter 150 8677522 = 1 ∧ iter 150 78097697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8677522 ↔ P 78097697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 412310. -/
theorem cell1_meet : iter 25 8677522 = iter 25 78097697 := by
  decide +kernel
/-- Cell 2 at j = 3766: u = 7 + 3766*8 = 30135, B = 17357842, arrivals 121/140. -/
theorem cell2_arrivals :
    iter 121 17357842 = 1 ∧ iter 140 156220577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17357842 ↔ P 156220577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17357842 ≠ iter k 156220577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3766: u = 11 + 3766*16 = 60267, B = 34713874, arrivals 84/179. -/
theorem cell3_arrivals :
    iter 84 34713874 = 1 ∧ iter 179 312424865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34713874 ↔ P 312424865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34713874 ≠ iter k 312424865 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3766: u = 19 + 3766*32 = 120531, B = 69425938, arrivals 142/161. -/
theorem cell4_arrivals :
    iter 142 69425938 = 1 ∧ iter 161 624833441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69425938 ↔ P 624833441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69425938 ≠ iter k 624833441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3766: u = 3 + 3766*64 = 241027, B = 138831634, arrivals 143/170. -/
theorem cell5_arrivals :
    iter 143 138831634 = 1 ∧ iter 170 1249484705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138831634 ↔ P 1249484705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138831634 ≠ iter k 1249484705 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3766: u = 99 + 3766*128 = 482147, B = 277716754, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 277716754 = 1 ∧ iter 152 2499450785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277716754 ↔ P 2499450785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 5015855. -/
theorem cell6_meet : iter 47 277716754 = iter 47 2499450785 := by
  decide +kernel
/-- Cell 7 at j = 3766: u = 35 + 3766*256 = 964131, B = 555339538, arrivals 210/210. -/
theorem cell7_arrivals :
    iter 210 555339538 = 1 ∧ iter 210 4998055841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555339538 ↔ P 4998055841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 63, value 3012410. -/
theorem cell7_meet : iter 63 555339538 = iter 63 4998055841 := by
  decide +kernel
/-- Cell 8 at j = 3766: u = 419 + 3766*512 = 1928611, B = 1110880018, arrivals 230/230. -/
theorem cell8_arrivals :
    iter 230 1110880018 = 1 ∧ iter 230 9997920161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1110880018 ↔ P 9997920161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 11133902. -/
theorem cell8_meet : iter 32 1110880018 = iter 32 9997920161 := by
  decide +kernel
/-- Cell 9 at j = 3766: u = 675 + 3766*1024 = 3857059, B = 2221666066, arrivals 128/242. -/
theorem cell9_arrivals :
    iter 128 2221666066 = 1 ∧ iter 242 19994994593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2221666066 ↔ P 19994994593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 241, value 2. -/
theorem cell9_meet : iter 241 2221666066 = iter 241 19994994593 := by
  decide +kernel
/-- Cell 10 at j = 3766: u = 163 + 3766*2048 = 7712931, B = 4442648338, arrivals 156/232. -/
theorem cell10_arrivals :
    iter 156 4442648338 = 1 ∧ iter 232 39983835041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4442648338 ↔ P 39983835041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 231, value 2. -/
theorem cell10_meet : iter 231 4442648338 = iter 231 39983835041 := by
  decide +kernel
/-- Cell 11 at j = 3766: u = 1187 + 3766*4096 = 15426723, B = 8885792530, arrivals 160/176. -/
theorem cell11_arrivals :
    iter 160 8885792530 = 1 ∧ iter 176 79972132769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8885792530 ↔ P 79972132769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 8885792530 = iter 175 79972132769 := by
  decide +kernel
/-- Cell 12 at j = 3766: u = 7331 + 3766*8192 = 30858403, B = 17774440210, arrivals 188/234. -/
theorem cell12_arrivals :
    iter 188 17774440210 = 1 ∧ iter 234 159969961889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17774440210 ↔ P 159969961889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 17774440210 = iter 233 159969961889 := by
  decide +kernel
/-- Cell 13 at j = 3766: u = 3235 + 3766*16384 = 61705379, B = 35542298386, arrivals 170/235. -/
theorem cell13_arrivals :
    iter 170 35542298386 = 1 ∧ iter 235 319880685473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35542298386 ↔ P 319880685473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35542298386 ≠ iter k 319880685473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3766: u = 11427 + 3766*32768 = 123415715, B = 71087451922, arrivals 236/163. -/
theorem cell14_arrivals :
    iter 236 71087451922 = 1 ∧ iter 163 639787067297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71087451922 ↔ P 639787067297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71087451922 ≠ iter k 639787067297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3766: u = 27811 + 3766*131072 = 493644963, B = 284339498770, arrivals 219/219. -/
theorem cell16_arrivals :
    iter 219 284339498770 = 1 ∧ iter 219 2559055488929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284339498770 ↔ P 2559055488929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 316646651. -/
theorem cell16_meet : iter 32 284339498770 = iter 32 2559055488929 := by
  decide +kernel
/-- Cell 17 at j = 3766: u = 224419 + 3766*262144 = 987458723, B = 568776224530, arrivals 163/239. -/
theorem cell17_arrivals :
    iter 163 568776224530 = 1 ∧ iter 239 5118986020769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568776224530 ↔ P 5118986020769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 568776224530 = iter 238 5118986020769 := by
  decide +kernel
/-- Cell 18 at j = 3766: u = 93347 + 3766*524288 = 1974561955, B = 1137347686162, arrivals 194/137. -/
theorem cell18_arrivals :
    iter 194 1137347686162 = 1 ∧ iter 137 10236129175457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137347686162 ↔ P 10236129175457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1137347686162 ≠ iter k 10236129175457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3766: u = 409824419 + 3766*452984832 = 1706350701731, B = 982858004197138, arrivals 188/226. -/
theorem cell28_arrivals :
    iter 188 982858004197138 = 1 ∧ iter 226 8845722037774241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982858004197138 ↔ P 8845722037774241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 982858004197138 = iter 225 8845722037774241 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3766: [0, 2, 3, 4, 5, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4338514 ≠ iter k 39046625 ∧
    iter k 17357842 ≠ iter k 156220577 ∧
    iter k 34713874 ≠ iter k 312424865 ∧
    iter k 69425938 ≠ iter k 624833441 ∧
    iter k 138831634 ≠ iter k 1249484705 ∧
    iter k 35542298386 ≠ iter k 319880685473 ∧
    iter k 71087451922 ≠ iter k 639787067297 ∧
    iter k 1137347686162 ≠ iter k 10236129175457 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3766

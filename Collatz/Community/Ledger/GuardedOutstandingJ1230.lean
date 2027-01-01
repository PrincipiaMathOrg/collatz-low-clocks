set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1230.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1230, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1230 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1230.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1230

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










/-- Cell 0 at j = 1230: u = 0 + 1230*2 = 2460, B = 1417042, arrivals 100/152. -/
theorem cell0_arrivals :
    iter 100 1417042 = 1 ∧ iter 152 12753377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1417042 ↔ P 12753377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 1417042 = iter 151 12753377 := by
  decide +kernel
/-- Cell 1 at j = 1230: u = 1 + 1230*4 = 4921, B = 2834578, arrivals 93/112. -/
theorem cell1_arrivals :
    iter 93 2834578 = 1 ∧ iter 112 25511201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2834578 ↔ P 25511201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2834578 ≠ iter k 25511201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1230: u = 7 + 1230*8 = 9847, B = 5671954, arrivals 159/178. -/
theorem cell2_arrivals :
    iter 159 5671954 = 1 ∧ iter 178 51047585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5671954 ↔ P 51047585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5671954 ≠ iter k 51047585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1230: u = 11 + 1230*16 = 19691, B = 11342098, arrivals 179/141. -/
theorem cell3_arrivals :
    iter 179 11342098 = 1 ∧ iter 141 102078881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11342098 ↔ P 102078881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 11342098 = iter 178 102078881 := by
  decide +kernel
/-- Cell 4 at j = 1230: u = 19 + 1230*32 = 39379, B = 22682386, arrivals 77/237. -/
theorem cell4_arrivals :
    iter 77 22682386 = 1 ∧ iter 237 204141473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22682386 ↔ P 204141473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 236, value 2. -/
theorem cell4_meet : iter 236 22682386 = iter 236 204141473 := by
  decide +kernel
/-- Cell 5 at j = 1230: u = 3 + 1230*64 = 78723, B = 45344530, arrivals 135/162. -/
theorem cell5_arrivals :
    iter 135 45344530 = 1 ∧ iter 162 408100769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45344530 ↔ P 408100769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 45344530 ≠ iter k 408100769 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1230: u = 99 + 1230*128 = 157539, B = 90742546, arrivals 98/182. -/
theorem cell6_arrivals :
    iter 98 90742546 = 1 ∧ iter 182 816682913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90742546 ↔ P 816682913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 90742546 = iter 181 816682913 := by
  decide +kernel
/-- Cell 7 at j = 1230: u = 35 + 1230*256 = 314915, B = 181391122, arrivals 80/175. -/
theorem cell7_arrivals :
    iter 80 181391122 = 1 ∧ iter 175 1632520097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181391122 ↔ P 1632520097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 181391122 ≠ iter k 1632520097 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1230: u = 419 + 1230*512 = 630179, B = 362983186, arrivals 203/203. -/
theorem cell8_arrivals :
    iter 203 362983186 = 1 ∧ iter 203 3266848673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362983186 ↔ P 3266848673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 40881719. -/
theorem cell8_meet : iter 19 362983186 = iter 19 3266848673 := by
  decide +kernel
/-- Cell 9 at j = 1230: u = 675 + 1230*1024 = 1260195, B = 725872402, arrivals 185/196. -/
theorem cell9_arrivals :
    iter 185 725872402 = 1 ∧ iter 196 6532851617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725872402 ↔ P 6532851617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 725872402 ≠ iter k 6532851617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1230: u = 163 + 1230*2048 = 2519203, B = 1451061010, arrivals 83/162. -/
theorem cell10_arrivals :
    iter 83 1451061010 = 1 ∧ iter 162 13059549089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1451061010 ↔ P 13059549089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1451061010 ≠ iter k 13059549089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1230: u = 1187 + 1230*4096 = 5039267, B = 2902617874, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 2902617874 = 1 ∧ iter 187 26123560865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2902617874 ↔ P 26123560865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 2588861. -/
theorem cell11_meet : iter 45 2902617874 = iter 45 26123560865 := by
  decide +kernel
/-- Cell 12 at j = 1230: u = 7331 + 1230*8192 = 10083491, B = 5808090898, arrivals 169/226. -/
theorem cell12_arrivals :
    iter 169 5808090898 = 1 ∧ iter 226 52272818081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5808090898 ↔ P 52272818081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5808090898 ≠ iter k 52272818081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1230: u = 3235 + 1230*16384 = 20155555, B = 11609599762, arrivals 143/273. -/
theorem cell13_arrivals :
    iter 143 11609599762 = 1 ∧ iter 273 104486397857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11609599762 ↔ P 104486397857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 272, value 2. -/
theorem cell13_meet : iter 272 11609599762 = iter 272 104486397857 := by
  decide +kernel
/-- Cell 14 at j = 1230: u = 11427 + 1230*32768 = 40316067, B = 23222054674, arrivals 171/117. -/
theorem cell14_arrivals :
    iter 171 23222054674 = 1 ∧ iter 117 208998492065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23222054674 ↔ P 208998492065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 23222054674 = iter 170 208998492065 := by
  decide +kernel
/-- Cell 16 at j = 1230: u = 27811 + 1230*131072 = 161246371, B = 92877909778, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 92877909778 = 1 ∧ iter 119 835901188001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92877909778 ↔ P 835901188001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 6219875. -/
theorem cell16_meet : iter 63 92877909778 = iter 63 835901188001 := by
  decide +kernel
/-- Cell 17 at j = 1230: u = 224419 + 1230*262144 = 322661539, B = 185853046546, arrivals 90/174. -/
theorem cell17_arrivals :
    iter 90 185853046546 = 1 ∧ iter 174 1672677418913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185853046546 ↔ P 1672677418913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 185853046546 = iter 173 1672677418913 := by
  decide +kernel
/-- Cell 18 at j = 1230: u = 93347 + 1230*524288 = 644967587, B = 371501330194, arrivals 194/167. -/
theorem cell18_arrivals :
    iter 194 371501330194 = 1 ∧ iter 167 3343511971745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371501330194 ↔ P 3343511971745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 371501330194 ≠ iter k 3343511971745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1230: u = 409824419 + 1230*452984832 = 557581167779, B = 321166752640786, arrivals 207/175. -/
theorem cell28_arrivals :
    iter 207 321166752640786 = 1 ∧ iter 175 2890500773767073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321166752640786 ↔ P 2890500773767073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 321166752640786 = iter 206 2890500773767073 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1230: [1, 2, 5, 7, 9, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2834578 ≠ iter k 25511201 ∧
    iter k 5671954 ≠ iter k 51047585 ∧
    iter k 45344530 ≠ iter k 408100769 ∧
    iter k 181391122 ≠ iter k 1632520097 ∧
    iter k 725872402 ≠ iter k 6532851617 ∧
    iter k 1451061010 ≠ iter k 13059549089 ∧
    iter k 5808090898 ≠ iter k 52272818081 ∧
    iter k 371501330194 ≠ iter k 3343511971745 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1230

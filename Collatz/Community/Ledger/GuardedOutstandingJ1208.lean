set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1208.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1208, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1208 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1208.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1208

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










/-- Cell 0 at j = 1208: u = 0 + 1208*2 = 2416, B = 1391698, arrivals 119/138. -/
theorem cell0_arrivals :
    iter 119 1391698 = 1 ∧ iter 138 12525281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1391698 ↔ P 12525281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1391698 ≠ iter k 12525281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1208: u = 1 + 1208*4 = 4833, B = 2783890, arrivals 112/120. -/
theorem cell1_arrivals :
    iter 112 2783890 = 1 ∧ iter 120 25055009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2783890 ↔ P 25055009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 2783890 = iter 119 25055009 := by
  decide +kernel
/-- Cell 2 at j = 1208: u = 7 + 1208*8 = 9671, B = 5570578, arrivals 56/78. -/
theorem cell2_arrivals :
    iter 56 5570578 = 1 ∧ iter 78 50135201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5570578 ↔ P 50135201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 77, value 2. -/
theorem cell2_meet : iter 77 5570578 = iter 77 50135201 := by
  decide +kernel
/-- Cell 3 at j = 1208: u = 11 + 1208*16 = 19339, B = 11139346, arrivals 198/198. -/
theorem cell3_arrivals :
    iter 198 11139346 = 1 ∧ iter 198 100254113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11139346 ↔ P 100254113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 53, value 254630. -/
theorem cell3_meet : iter 53 11139346 = iter 53 100254113 := by
  decide +kernel
/-- Cell 4 at j = 1208: u = 19 + 1208*32 = 38675, B = 22276882, arrivals 123/153. -/
theorem cell4_arrivals :
    iter 123 22276882 = 1 ∧ iter 153 200491937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22276882 ↔ P 200491937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 22276882 = iter 152 200491937 := by
  decide +kernel
/-- Cell 5 at j = 1208: u = 3 + 1208*64 = 77315, B = 44533522, arrivals 200/200. -/
theorem cell5_arrivals :
    iter 200 44533522 = 1 ∧ iter 200 400801697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44533522 ↔ P 400801697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 158879. -/
theorem cell5_meet : iter 43 44533522 = iter 43 400801697 := by
  decide +kernel
/-- Cell 6 at j = 1208: u = 99 + 1208*128 = 154723, B = 89120530, arrivals 125/128. -/
theorem cell6_arrivals :
    iter 125 89120530 = 1 ∧ iter 128 802084769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89120530 ↔ P 802084769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 89120530 ≠ iter k 802084769 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1208: u = 35 + 1208*256 = 309283, B = 178147090, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 178147090 = 1 ∧ iter 202 1603323809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178147090 ↔ P 1603323809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17834825. -/
theorem cell7_meet : iter 16 178147090 = iter 16 1603323809 := by
  decide +kernel
/-- Cell 8 at j = 1208: u = 419 + 1208*512 = 618915, B = 356495122, arrivals 84/84. -/
theorem cell8_arrivals :
    iter 84 356495122 = 1 ∧ iter 84 3208456097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356495122 ↔ P 3208456097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 26767325. -/
theorem cell8_meet : iter 18 356495122 = iter 18 3208456097 := by
  decide +kernel
/-- Cell 9 at j = 1208: u = 675 + 1208*1024 = 1237667, B = 712896274, arrivals 128/166. -/
theorem cell9_arrivals :
    iter 128 712896274 = 1 ∧ iter 166 6416066465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712896274 ↔ P 6416066465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 712896274 = iter 165 6416066465 := by
  decide +kernel
/-- Cell 10 at j = 1208: u = 163 + 1208*2048 = 2474147, B = 1425108754, arrivals 132/186. -/
theorem cell10_arrivals :
    iter 132 1425108754 = 1 ∧ iter 186 12825978785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1425108754 ↔ P 12825978785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 1425108754 = iter 185 12825978785 := by
  decide +kernel
/-- Cell 11 at j = 1208: u = 1187 + 1208*4096 = 4949155, B = 2850713362, arrivals 206/130. -/
theorem cell11_arrivals :
    iter 206 2850713362 = 1 ∧ iter 130 25656420257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2850713362 ↔ P 25656420257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 205, value 2. -/
theorem cell11_meet : iter 205 2850713362 = iter 205 25656420257 := by
  decide +kernel
/-- Cell 12 at j = 1208: u = 7331 + 1208*8192 = 9903267, B = 5704281874, arrivals 88/88. -/
theorem cell12_arrivals :
    iter 88 5704281874 = 1 ∧ iter 88 51338536865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5704281874 ↔ P 51338536865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 47, value 423974. -/
theorem cell12_meet : iter 47 5704281874 = iter 47 51338536865 := by
  decide +kernel
/-- Cell 13 at j = 1208: u = 3235 + 1208*16384 = 19795107, B = 11401981714, arrivals 208/151. -/
theorem cell13_arrivals :
    iter 208 11401981714 = 1 ∧ iter 151 102617835425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11401981714 ↔ P 102617835425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11401981714 ≠ iter k 102617835425 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1208: u = 11427 + 1208*32768 = 39595171, B = 22806818578, arrivals 133/209. -/
theorem cell14_arrivals :
    iter 133 22806818578 = 1 ∧ iter 209 205261367201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22806818578 ↔ P 205261367201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 22806818578 = iter 208 205261367201 := by
  decide +kernel
/-- Cell 16 at j = 1208: u = 27811 + 1208*131072 = 158362787, B = 91216965394, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 91216965394 = 1 ∧ iter 154 820952688545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91216965394 ↔ P 820952688545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 105, value 4844. -/
theorem cell16_meet : iter 105 91216965394 = iter 105 820952688545 := by
  decide +kernel
/-- Cell 17 at j = 1208: u = 224419 + 1208*262144 = 316894371, B = 182531157778, arrivals 204/166. -/
theorem cell17_arrivals :
    iter 204 182531157778 = 1 ∧ iter 166 1642780420001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182531157778 ↔ P 1642780420001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 182531157778 = iter 203 1642780420001 := by
  decide +kernel
/-- Cell 18 at j = 1208: u = 93347 + 1208*524288 = 633433251, B = 364857552658, arrivals 213/148. -/
theorem cell18_arrivals :
    iter 213 364857552658 = 1 ∧ iter 148 3283717973921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364857552658 ↔ P 3283717973921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 364857552658 ≠ iter k 3283717973921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1208: u = 409824419 + 1208*452984832 = 547615501475, B = 315426528849682, arrivals 145/256. -/
theorem cell28_arrivals :
    iter 145 315426528849682 = 1 ∧ iter 256 2838838759647137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315426528849682 ↔ P 2838838759647137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 315426528849682 ≠ iter k 2838838759647137 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1208: [0, 6, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1391698 ≠ iter k 12525281 ∧
    iter k 89120530 ≠ iter k 802084769 ∧
    iter k 11401981714 ≠ iter k 102617835425 ∧
    iter k 364857552658 ≠ iter k 3283717973921 ∧
    iter k 315426528849682 ≠ iter k 2838838759647137 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1208

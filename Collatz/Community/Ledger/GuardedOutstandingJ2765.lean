set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2765.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2765, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2765 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2765.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2765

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










/-- Cell 0 at j = 2765: u = 0 + 2765*2 = 5530, B = 3185362, arrivals 128/212. -/
theorem cell0_arrivals :
    iter 128 3185362 = 1 ∧ iter 212 28668257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3185362 ↔ P 28668257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 211, value 2. -/
theorem cell0_meet : iter 211 3185362 = iter 211 28668257 := by
  decide +kernel
/-- Cell 1 at j = 2765: u = 1 + 2765*4 = 11061, B = 6371218, arrivals 72/175. -/
theorem cell1_arrivals :
    iter 72 6371218 = 1 ∧ iter 175 57340961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6371218 ↔ P 57340961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6371218 ≠ iter k 57340961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2765: u = 7 + 2765*8 = 22127, B = 12745234, arrivals 73/92. -/
theorem cell2_arrivals :
    iter 73 12745234 = 1 ∧ iter 92 114707105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12745234 ↔ P 114707105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12745234 ≠ iter k 114707105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2765: u = 11 + 2765*16 = 44251, B = 25488658, arrivals 74/196. -/
theorem cell3_arrivals :
    iter 74 25488658 = 1 ∧ iter 196 229397921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25488658 ↔ P 229397921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 195, value 2. -/
theorem cell3_meet : iter 195 25488658 = iter 195 229397921 := by
  decide +kernel
/-- Cell 4 at j = 2765: u = 19 + 2765*32 = 88499, B = 50975506, arrivals 159/159. -/
theorem cell4_arrivals :
    iter 159 50975506 = 1 ∧ iter 159 458779553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50975506 ↔ P 458779553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 272792. -/
theorem cell4_meet : iter 44 50975506 = iter 44 458779553 := by
  decide +kernel
/-- Cell 5 at j = 2765: u = 3 + 2765*64 = 176963, B = 101930770, arrivals 179/114. -/
theorem cell5_arrivals :
    iter 179 101930770 = 1 ∧ iter 114 917376929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101930770 ↔ P 917376929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 101930770 ≠ iter k 917376929 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2765: u = 99 + 2765*128 = 354019, B = 203915026, arrivals 104/180. -/
theorem cell6_arrivals :
    iter 104 203915026 = 1 ∧ iter 180 1835235233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203915026 ↔ P 1835235233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 203915026 = iter 179 1835235233 := by
  decide +kernel
/-- Cell 7 at j = 2765: u = 35 + 2765*256 = 707875, B = 407736082, arrivals 105/143. -/
theorem cell7_arrivals :
    iter 105 407736082 = 1 ∧ iter 143 3669624737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407736082 ↔ P 3669624737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 142, value 2. -/
theorem cell7_meet : iter 142 407736082 = iter 142 3669624737 := by
  decide +kernel
/-- Cell 8 at j = 2765: u = 419 + 2765*512 = 1416099, B = 815673106, arrivals 98/136. -/
theorem cell8_arrivals :
    iter 98 815673106 = 1 ∧ iter 136 7341057953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815673106 ↔ P 7341057953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 135, value 2. -/
theorem cell8_meet : iter 135 815673106 = iter 135 7341057953 := by
  decide +kernel
/-- Cell 9 at j = 2765: u = 675 + 2765*1024 = 2832035, B = 1631252242, arrivals 107/80. -/
theorem cell9_arrivals :
    iter 107 1631252242 = 1 ∧ iter 80 14681270177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1631252242 ↔ P 14681270177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1631252242 ≠ iter k 14681270177 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2765: u = 163 + 2765*2048 = 5662883, B = 3261820690, arrivals 222/222. -/
theorem cell10_arrivals :
    iter 222 3261820690 = 1 ∧ iter 222 29356386209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3261820690 ↔ P 29356386209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 104, value 9353. -/
theorem cell10_meet : iter 104 3261820690 = iter 104 29356386209 := by
  decide +kernel
/-- Cell 11 at j = 2765: u = 1187 + 2765*4096 = 11326627, B = 6524137234, arrivals 177/193. -/
theorem cell11_arrivals :
    iter 177 6524137234 = 1 ∧ iter 193 58717235105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6524137234 ↔ P 58717235105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 6524137234 = iter 192 58717235105 := by
  decide +kernel
/-- Cell 12 at j = 2765: u = 7331 + 2765*8192 = 22658211, B = 13051129618, arrivals 270/224. -/
theorem cell12_arrivals :
    iter 270 13051129618 = 1 ∧ iter 224 117460166561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13051129618 ↔ P 117460166561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 269, value 2. -/
theorem cell12_meet : iter 269 13051129618 = iter 269 117460166561 := by
  decide +kernel
/-- Cell 13 at j = 2765: u = 3235 + 2765*16384 = 45304995, B = 26095677202, arrivals 149/149. -/
theorem cell13_arrivals :
    iter 149 26095677202 = 1 ∧ iter 149 234861094817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26095677202 ↔ P 234861094817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 76, value 1399646. -/
theorem cell13_meet : iter 76 26095677202 = iter 76 234861094817 := by
  decide +kernel
/-- Cell 14 at j = 2765: u = 11427 + 2765*32768 = 90614947, B = 52194209554, arrivals 253/234. -/
theorem cell14_arrivals :
    iter 253 52194209554 = 1 ∧ iter 234 469747885985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52194209554 ↔ P 469747885985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52194209554 ≠ iter k 469747885985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2765: u = 27811 + 2765*131072 = 362441891, B = 208766529298, arrivals 228/228. -/
theorem cell16_arrivals :
    iter 228 208766529298 = 1 ∧ iter 228 1878898763681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208766529298 ↔ P 1878898763681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 87182606. -/
theorem cell16_meet : iter 35 208766529298 = iter 35 1878898763681 := by
  decide +kernel
/-- Cell 17 at j = 2765: u = 224419 + 2765*262144 = 725052579, B = 417630285586, arrivals 145/229. -/
theorem cell17_arrivals :
    iter 145 417630285586 = 1 ∧ iter 229 3758672570273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417630285586 ↔ P 3758672570273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 417630285586 = iter 228 3758672570273 := by
  decide +kernel
/-- Cell 18 at j = 2765: u = 93347 + 2765*524288 = 1449749667, B = 835055808274, arrivals 154/200. -/
theorem cell18_arrivals :
    iter 154 835055808274 = 1 ∧ iter 200 7515502274465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835055808274 ↔ P 7515502274465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 835055808274 = iter 199 7515502274465 := by
  decide +kernel
/-- Cell 28 at j = 2765: u = 409824419 + 2765*452984832 = 1252912884899, B = 721677821701906, arrivals 170/235. -/
theorem cell28_arrivals :
    iter 170 721677821701906 = 1 ∧ iter 235 6495100395317153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721677821701906 ↔ P 6495100395317153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 721677821701906 ≠ iter k 6495100395317153 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2765: [1, 2, 5, 9, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6371218 ≠ iter k 57340961 ∧
    iter k 12745234 ≠ iter k 114707105 ∧
    iter k 101930770 ≠ iter k 917376929 ∧
    iter k 1631252242 ≠ iter k 14681270177 ∧
    iter k 52194209554 ≠ iter k 469747885985 ∧
    iter k 721677821701906 ≠ iter k 6495100395317153 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2765

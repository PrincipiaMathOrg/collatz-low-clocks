set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3296.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3296, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3296 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3296.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3296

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










/-- Cell 0 at j = 3296: u = 0 + 3296*2 = 6592, B = 3797074, arrivals 160/179. -/
theorem cell0_arrivals :
    iter 160 3797074 = 1 ∧ iter 179 34173665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3797074 ↔ P 34173665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3797074 ≠ iter k 34173665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3296: u = 1 + 3296*4 = 13185, B = 7594642, arrivals 161/72. -/
theorem cell1_arrivals :
    iter 161 7594642 = 1 ∧ iter 72 68351777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7594642 ↔ P 68351777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7594642 ≠ iter k 68351777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3296: u = 7 + 3296*8 = 26375, B = 15192082, arrivals 78/78. -/
theorem cell2_arrivals :
    iter 78 15192082 = 1 ∧ iter 78 136728737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15192082 ↔ P 136728737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 192710. -/
theorem cell2_meet : iter 38 15192082 = iter 38 136728737 := by
  decide +kernel
/-- Cell 3 at j = 3296: u = 11 + 3296*16 = 52747, B = 30382354, arrivals 79/163. -/
theorem cell3_arrivals :
    iter 79 30382354 = 1 ∧ iter 163 273441185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30382354 ↔ P 273441185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 30382354 = iter 162 273441185 := by
  decide +kernel
/-- Cell 4 at j = 3296: u = 19 + 3296*32 = 105491, B = 60762898, arrivals 80/75. -/
theorem cell4_arrivals :
    iter 80 60762898 = 1 ∧ iter 75 546866081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60762898 ↔ P 546866081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60762898 ≠ iter k 546866081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3296: u = 3 + 3296*64 = 210947, B = 121505554, arrivals 165/76. -/
theorem cell5_arrivals :
    iter 165 121505554 = 1 ∧ iter 76 1093549985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121505554 ↔ P 1093549985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 121505554 ≠ iter k 1093549985 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3296: u = 99 + 3296*128 = 421987, B = 243064594, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 243064594 = 1 ∧ iter 139 2187581345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243064594 ↔ P 2187581345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 55, value 51446. -/
theorem cell6_meet : iter 55 243064594 = iter 55 2187581345 := by
  decide +kernel
/-- Cell 7 at j = 3296: u = 35 + 3296*256 = 843811, B = 486035218, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 486035218 = 1 ∧ iter 167 4374316961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486035218 ↔ P 4374316961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48658403. -/
theorem cell7_meet : iter 16 486035218 = iter 16 4374316961 := by
  decide +kernel
/-- Cell 8 at j = 3296: u = 419 + 3296*512 = 1687971, B = 972271378, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 972271378 = 1 ∧ iter 141 8750442401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972271378 ↔ P 8750442401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 73002692. -/
theorem cell8_meet : iter 18 972271378 = iter 18 8750442401 := by
  decide +kernel
/-- Cell 9 at j = 3296: u = 675 + 3296*1024 = 3375779, B = 1944448786, arrivals 161/169. -/
theorem cell9_arrivals :
    iter 161 1944448786 = 1 ∧ iter 169 17500039073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1944448786 ↔ P 17500039073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 1944448786 = iter 168 17500039073 := by
  decide +kernel
/-- Cell 10 at j = 3296: u = 163 + 3296*2048 = 6750371, B = 3888213778, arrivals 170/189. -/
theorem cell10_arrivals :
    iter 170 3888213778 = 1 ∧ iter 189 34993924001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3888213778 ↔ P 34993924001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3888213778 ≠ iter k 34993924001 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3296: u = 1187 + 3296*4096 = 13501603, B = 7776923410, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 7776923410 = 1 ∧ iter 171 69992310689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7776923410 ↔ P 69992310689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 62, value 12860. -/
theorem cell11_meet : iter 62 7776923410 = iter 62 69992310689 := by
  decide +kernel
/-- Cell 12 at j = 3296: u = 7331 + 3296*8192 = 27008163, B = 15556701970, arrivals 145/118. -/
theorem cell12_arrivals :
    iter 145 15556701970 = 1 ∧ iter 118 140010317729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15556701970 ↔ P 140010317729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15556701970 ≠ iter k 140010317729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3296: u = 3235 + 3296*16384 = 54004899, B = 31106821906, arrivals 192/168. -/
theorem cell13_arrivals :
    iter 192 31106821906 = 1 ∧ iter 168 279961397153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31106821906 ↔ P 279961397153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 31106821906 = iter 191 279961397153 := by
  decide +kernel
/-- Cell 14 at j = 3296: u = 11427 + 3296*32768 = 108014755, B = 62216498962, arrivals 174/174. -/
theorem cell14_arrivals :
    iter 174 62216498962 = 1 ∧ iter 174 559948490657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62216498962 ↔ P 559948490657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 57, value 3292076. -/
theorem cell14_meet : iter 57 62216498962 = iter 57 559948490657 := by
  decide +kernel
/-- Cell 16 at j = 3296: u = 27811 + 3296*131072 = 432041123, B = 248855686930, arrivals 271/171. -/
theorem cell16_arrivals :
    iter 271 248855686930 = 1 ∧ iter 171 2239701182369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248855686930 ↔ P 2239701182369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 270, value 2. -/
theorem cell16_meet : iter 270 248855686930 = iter 270 2239701182369 := by
  decide +kernel
/-- Cell 17 at j = 3296: u = 224419 + 3296*262144 = 864251043, B = 497808600850, arrivals 150/139. -/
theorem cell17_arrivals :
    iter 150 497808600850 = 1 ∧ iter 139 4480277407649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497808600850 ↔ P 4480277407649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 497808600850 ≠ iter k 4480277407649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3296: u = 93347 + 3296*524288 = 1728146595, B = 995412438802, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 995412438802 = 1 ∧ iter 189 8958711949217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995412438802 ↔ P 8958711949217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 1251308. -/
theorem cell18_meet : iter 83 995412438802 = iter 83 8958711949217 := by
  decide +kernel
/-- Cell 28 at j = 3296: u = 409824419 + 3296*452984832 = 1493447830691, B = 860225950478098, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 860225950478098 = 1 ∧ iter 194 7742033554302881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860225950478098 ↔ P 7742033554302881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 83, value 120151883. -/
theorem cell28_meet : iter 83 860225950478098 = iter 83 7742033554302881 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3296: [0, 1, 4, 5, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3797074 ≠ iter k 34173665 ∧
    iter k 7594642 ≠ iter k 68351777 ∧
    iter k 60762898 ≠ iter k 546866081 ∧
    iter k 121505554 ≠ iter k 1093549985 ∧
    iter k 3888213778 ≠ iter k 34993924001 ∧
    iter k 15556701970 ≠ iter k 140010317729 ∧
    iter k 497808600850 ≠ iter k 4480277407649 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3296

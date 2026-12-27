set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1389.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1389, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1389 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1389.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1389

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










/-- Cell 0 at j = 1389: u = 0 + 1389*2 = 2778, B = 1600210, arrivals 108/165. -/
theorem cell0_arrivals :
    iter 108 1600210 = 1 ∧ iter 165 14401889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1600210 ↔ P 14401889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1600210 ≠ iter k 14401889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1389: u = 1 + 1389*4 = 5557, B = 3200914, arrivals 101/128. -/
theorem cell1_arrivals :
    iter 101 3200914 = 1 ∧ iter 128 28808225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3200914 ↔ P 28808225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3200914 ≠ iter k 28808225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1389: u = 7 + 1389*8 = 11119, B = 6404626, arrivals 99/67. -/
theorem cell2_arrivals :
    iter 99 6404626 = 1 ∧ iter 67 57641633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6404626 ↔ P 57641633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 98, value 2. -/
theorem cell2_meet : iter 98 6404626 = iter 98 57641633 := by
  decide +kernel
/-- Cell 3 at j = 1389: u = 11 + 1389*16 = 22235, B = 12807442, arrivals 73/100. -/
theorem cell3_arrivals :
    iter 73 12807442 = 1 ∧ iter 100 115266977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12807442 ↔ P 115266977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12807442 ≠ iter k 115266977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1389: u = 19 + 1389*32 = 44467, B = 25613074, arrivals 158/139. -/
theorem cell4_arrivals :
    iter 158 25613074 = 1 ∧ iter 139 230517665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25613074 ↔ P 230517665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25613074 ≠ iter k 230517665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1389: u = 3 + 1389*64 = 88899, B = 51205906, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 51205906 = 1 ∧ iter 159 460853153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51205906 ↔ P 460853153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 6158594. -/
theorem cell5_meet : iter 30 51205906 = iter 30 460853153 := by
  decide +kernel
/-- Cell 6 at j = 1389: u = 99 + 1389*128 = 177891, B = 102465298, arrivals 179/160. -/
theorem cell6_arrivals :
    iter 179 102465298 = 1 ∧ iter 160 922187681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102465298 ↔ P 922187681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 102465298 ≠ iter k 922187681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1389: u = 35 + 1389*256 = 355619, B = 204836626, arrivals 245/115. -/
theorem cell7_arrivals :
    iter 245 204836626 = 1 ∧ iter 115 1843529633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204836626 ↔ P 1843529633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 244, value 2. -/
theorem cell7_meet : iter 244 204836626 = iter 244 1843529633 := by
  decide +kernel
/-- Cell 8 at j = 1389: u = 419 + 1389*512 = 711587, B = 409874194, arrivals 143/89. -/
theorem cell8_arrivals :
    iter 143 409874194 = 1 ∧ iter 89 3688867745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409874194 ↔ P 3688867745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 142, value 2. -/
theorem cell8_meet : iter 142 409874194 = iter 142 3688867745 := by
  decide +kernel
/-- Cell 9 at j = 1389: u = 675 + 1389*1024 = 1423011, B = 819654418, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 819654418 = 1 ∧ iter 144 7376889761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819654418 ↔ P 7376889761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 59, value 292754. -/
theorem cell9_meet : iter 59 819654418 = iter 59 7376889761 := by
  decide +kernel
/-- Cell 10 at j = 1389: u = 163 + 1389*2048 = 2844835, B = 1638625042, arrivals 137/240. -/
theorem cell10_arrivals :
    iter 137 1638625042 = 1 ∧ iter 240 14747625377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1638625042 ↔ P 14747625377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1638625042 ≠ iter k 14747625377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1389: u = 1187 + 1389*4096 = 5690531, B = 3277745938, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 3277745938 = 1 ∧ iter 149 29499713441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3277745938 ↔ P 29499713441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 18478982. -/
theorem cell11_meet : iter 36 3277745938 = iter 36 29499713441 := by
  decide +kernel
/-- Cell 12 at j = 1389: u = 7331 + 1389*8192 = 11386019, B = 6558347026, arrivals 109/166. -/
theorem cell12_arrivals :
    iter 109 6558347026 = 1 ∧ iter 166 59025123233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6558347026 ↔ P 59025123233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6558347026 ≠ iter k 59025123233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1389: u = 3235 + 1389*16384 = 22760611, B = 13110112018, arrivals 110/129. -/
theorem cell13_arrivals :
    iter 110 13110112018 = 1 ∧ iter 129 117991008161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13110112018 ↔ P 117991008161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13110112018 ≠ iter k 117991008161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1389: u = 11427 + 1389*32768 = 45526179, B = 26223079186, arrivals 206/195. -/
theorem cell14_arrivals :
    iter 206 26223079186 = 1 ∧ iter 195 236007712673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26223079186 ↔ P 236007712673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26223079186 ≠ iter k 236007712673 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1389: u = 27811 + 1389*131072 = 182086819, B = 104882007826, arrivals 254/116. -/
theorem cell16_arrivals :
    iter 254 104882007826 = 1 ∧ iter 116 943938070433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104882007826 ↔ P 943938070433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 253, value 2. -/
theorem cell16_meet : iter 253 104882007826 = iter 253 943938070433 := by
  decide +kernel
/-- Cell 17 at j = 1389: u = 224419 + 1389*262144 = 364342435, B = 209861242642, arrivals 198/171. -/
theorem cell17_arrivals :
    iter 198 209861242642 = 1 ∧ iter 171 1888751183777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209861242642 ↔ P 1888751183777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 209861242642 ≠ iter k 1888751183777 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1389: u = 93347 + 1389*524288 = 728329379, B = 419517722386, arrivals 118/183. -/
theorem cell18_arrivals :
    iter 118 419517722386 = 1 ∧ iter 183 3775659501473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419517722386 ↔ P 3775659501473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 419517722386 ≠ iter k 3775659501473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1389: u = 409824419 + 1389*452984832 = 629605756067, B = 362652915494674, arrivals 215/204. -/
theorem cell28_arrivals :
    iter 215 362652915494674 = 1 ∧ iter 204 3263876239452065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362652915494674 ↔ P 3263876239452065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 362652915494674 ≠ iter k 3263876239452065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 1389: [0, 1, 3, 4, 6, 10, 12, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1600210 ≠ iter k 14401889 ∧
    iter k 3200914 ≠ iter k 28808225 ∧
    iter k 12807442 ≠ iter k 115266977 ∧
    iter k 25613074 ≠ iter k 230517665 ∧
    iter k 102465298 ≠ iter k 922187681 ∧
    iter k 1638625042 ≠ iter k 14747625377 ∧
    iter k 6558347026 ≠ iter k 59025123233 ∧
    iter k 13110112018 ≠ iter k 117991008161 ∧
    iter k 26223079186 ≠ iter k 236007712673 ∧
    iter k 209861242642 ≠ iter k 1888751183777 ∧
    iter k 419517722386 ≠ iter k 3775659501473 ∧
    iter k 362652915494674 ≠ iter k 3263876239452065 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1389

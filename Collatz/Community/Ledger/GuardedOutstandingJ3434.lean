set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3434.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3434, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3434 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3434.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3434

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










/-- Cell 0 at j = 3434: u = 0 + 3434*2 = 6868, B = 3956050, arrivals 160/114. -/
theorem cell0_arrivals :
    iter 160 3956050 = 1 ∧ iter 114 35604449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3956050 ↔ P 35604449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3956050 = iter 159 35604449 := by
  decide +kernel
/-- Cell 1 at j = 3434: u = 1 + 3434*4 = 13737, B = 7912594, arrivals 85/161. -/
theorem cell1_arrivals :
    iter 85 7912594 = 1 ∧ iter 161 71213345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7912594 ↔ P 71213345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 7912594 = iter 160 71213345 := by
  decide +kernel
/-- Cell 2 at j = 3434: u = 7 + 3434*8 = 27479, B = 15827986, arrivals 70/132. -/
theorem cell2_arrivals :
    iter 70 15827986 = 1 ∧ iter 132 142451873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15827986 ↔ P 142451873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 15827986 = iter 131 142451873 := by
  decide +kernel
/-- Cell 3 at j = 3434: u = 11 + 3434*16 = 54955, B = 31654162, arrivals 101/133. -/
theorem cell3_arrivals :
    iter 101 31654162 = 1 ∧ iter 133 284887457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31654162 ↔ P 284887457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 31654162 = iter 132 284887457 := by
  decide +kernel
/-- Cell 4 at j = 3434: u = 19 + 3434*32 = 109907, B = 63306514, arrivals 53/199. -/
theorem cell4_arrivals :
    iter 53 63306514 = 1 ∧ iter 199 569758625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63306514 ↔ P 569758625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 198, value 2. -/
theorem cell4_meet : iter 198 63306514 = iter 198 569758625 := by
  decide +kernel
/-- Cell 5 at j = 3434: u = 3 + 3434*64 = 219779, B = 126592786, arrivals 146/89. -/
theorem cell5_arrivals :
    iter 146 126592786 = 1 ∧ iter 89 1139335073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126592786 ↔ P 1139335073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 126592786 ≠ iter k 1139335073 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3434: u = 99 + 3434*128 = 439651, B = 253239058, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 253239058 = 1 ∧ iter 104 2279151521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253239058 ↔ P 2279151521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 48130139. -/
theorem cell6_meet : iter 23 253239058 = iter 23 2279151521 := by
  decide +kernel
/-- Cell 7 at j = 3434: u = 35 + 3434*256 = 879139, B = 506384146, arrivals 129/213. -/
theorem cell7_arrivals :
    iter 129 506384146 = 1 ∧ iter 213 4557457313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506384146 ↔ P 4557457313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 212, value 2. -/
theorem cell7_meet : iter 212 506384146 = iter 212 4557457313 := by
  decide +kernel
/-- Cell 8 at j = 3434: u = 419 + 3434*512 = 1758627, B = 1012969234, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 1012969234 = 1 ∧ iter 122 9116723105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012969234 ↔ P 9116723105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 256697363. -/
theorem cell8_meet : iter 21 1012969234 = iter 21 9116723105 := by
  decide +kernel
/-- Cell 9 at j = 3434: u = 675 + 3434*1024 = 3517091, B = 2025844498, arrivals 139/196. -/
theorem cell9_arrivals :
    iter 139 2025844498 = 1 ∧ iter 196 18232600481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2025844498 ↔ P 18232600481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2025844498 ≠ iter k 18232600481 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3434: u = 163 + 3434*2048 = 7032995, B = 4051005202, arrivals 124/140. -/
theorem cell10_arrivals :
    iter 124 4051005202 = 1 ∧ iter 140 36459046817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4051005202 ↔ P 36459046817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4051005202 = iter 139 36459046817 := by
  decide +kernel
/-- Cell 11 at j = 3434: u = 1187 + 3434*4096 = 14066851, B = 8102506258, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 8102506258 = 1 ∧ iter 109 72922556321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8102506258 ↔ P 72922556321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 84, value 137504. -/
theorem cell11_meet : iter 84 8102506258 = iter 84 72922556321 := by
  decide +kernel
/-- Cell 12 at j = 3434: u = 7331 + 3434*8192 = 28138659, B = 16207867666, arrivals 110/164. -/
theorem cell12_arrivals :
    iter 110 16207867666 = 1 ∧ iter 164 145870808993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16207867666 ↔ P 145870808993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 16207867666 = iter 163 145870808993 := by
  decide +kernel
/-- Cell 13 at j = 3434: u = 3235 + 3434*16384 = 56265891, B = 32409153298, arrivals 111/219. -/
theorem cell13_arrivals :
    iter 111 32409153298 = 1 ∧ iter 219 291682379681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32409153298 ↔ P 291682379681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 32409153298 = iter 218 291682379681 := by
  decide +kernel
/-- Cell 14 at j = 3434: u = 11427 + 3434*32768 = 112536739, B = 64821161746, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 64821161746 = 1 ∧ iter 128 583390455713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64821161746 ↔ P 583390455713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 55, value 13719584. -/
theorem cell14_meet : iter 55 64821161746 = iter 55 583390455713 := by
  decide +kernel
/-- Cell 16 at j = 3434: u = 27811 + 3434*131072 = 450129059, B = 259274338066, arrivals 114/222. -/
theorem cell16_arrivals :
    iter 114 259274338066 = 1 ∧ iter 222 2333469042593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259274338066 ↔ P 2333469042593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 221, value 2. -/
theorem cell16_meet : iter 221 259274338066 = iter 221 2333469042593 := by
  decide +kernel
/-- Cell 17 at j = 3434: u = 224419 + 3434*262144 = 900426915, B = 518645903122, arrivals 101/131. -/
theorem cell17_arrivals :
    iter 101 518645903122 = 1 ∧ iter 131 4667813128097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518645903122 ↔ P 4667813128097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 130, value 2. -/
theorem cell17_meet : iter 130 518645903122 = iter 130 4667813128097 := by
  decide +kernel
/-- Cell 18 at j = 3434: u = 93347 + 3434*524288 = 1800498339, B = 1037087043346, arrivals 216/216. -/
theorem cell18_arrivals :
    iter 216 1037087043346 = 1 ∧ iter 216 9333783390113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037087043346 ↔ P 9333783390113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 95, value 18794396. -/
theorem cell18_meet : iter 95 1037087043346 = iter 95 9333783390113 := by
  decide +kernel
/-- Cell 28 at j = 3434: u = 409824419 + 3434*452984832 = 1555959737507, B = 896232808804114, arrivals 175/210. -/
theorem cell28_arrivals :
    iter 175 896232808804114 = 1 ∧ iter 210 8066095279237025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896232808804114 ↔ P 8066095279237025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 896232808804114 ≠ iter k 8066095279237025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 3434: [5, 9, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 126592786 ≠ iter k 1139335073 ∧
    iter k 2025844498 ≠ iter k 18232600481 ∧
    iter k 896232808804114 ≠ iter k 8066095279237025 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3434

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2731.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2731, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2731 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2731.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2731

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










/-- Cell 0 at j = 2731: u = 0 + 2731*2 = 5462, B = 3146194, arrivals 71/147. -/
theorem cell0_arrivals :
    iter 71 3146194 = 1 ∧ iter 147 28315745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3146194 ↔ P 28315745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 3146194 = iter 146 28315745 := by
  decide +kernel
/-- Cell 1 at j = 2731: u = 1 + 2731*4 = 10925, B = 6292882, arrivals 72/194. -/
theorem cell1_arrivals :
    iter 72 6292882 = 1 ∧ iter 194 56635937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6292882 ↔ P 56635937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 193, value 2. -/
theorem cell1_meet : iter 193 6292882 = iter 193 56635937 := by
  decide +kernel
/-- Cell 2 at j = 2731: u = 7 + 2731*8 = 21855, B = 12588562, arrivals 57/176. -/
theorem cell2_arrivals :
    iter 57 12588562 = 1 ∧ iter 176 113297057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12588562 ↔ P 113297057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12588562 ≠ iter k 113297057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2731: u = 11 + 2731*16 = 43707, B = 25175314, arrivals 120/158. -/
theorem cell3_arrivals :
    iter 120 25175314 = 1 ∧ iter 158 226577825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25175314 ↔ P 226577825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 25175314 = iter 157 226577825 := by
  decide +kernel
/-- Cell 4 at j = 2731: u = 19 + 2731*32 = 87411, B = 50348818, arrivals 94/121. -/
theorem cell4_arrivals :
    iter 94 50348818 = 1 ∧ iter 121 453139361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50348818 ↔ P 453139361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50348818 ≠ iter k 453139361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2731: u = 3 + 2731*64 = 174787, B = 100677394, arrivals 114/198. -/
theorem cell5_arrivals :
    iter 114 100677394 = 1 ∧ iter 198 906096545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100677394 ↔ P 906096545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 197, value 2. -/
theorem cell5_meet : iter 197 100677394 = iter 197 906096545 := by
  decide +kernel
/-- Cell 6 at j = 2731: u = 99 + 2731*128 = 349667, B = 201408274, arrivals 180/115. -/
theorem cell6_arrivals :
    iter 180 201408274 = 1 ∧ iter 115 1812674465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201408274 ↔ P 1812674465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 201408274 ≠ iter k 1812674465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2731: u = 35 + 2731*256 = 699171, B = 402722578, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 402722578 = 1 ∧ iter 127 3624503201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402722578 ↔ P 3624503201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 204108518. -/
theorem cell7_meet : iter 20 402722578 = iter 20 3624503201 := by
  decide +kernel
/-- Cell 8 at j = 2731: u = 419 + 2731*512 = 1398691, B = 805646098, arrivals 117/125. -/
theorem cell8_arrivals :
    iter 117 805646098 = 1 ∧ iter 125 7250814881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805646098 ↔ P 7250814881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 124, value 2. -/
theorem cell8_meet : iter 124 805646098 = iter 124 7250814881 := by
  decide +kernel
/-- Cell 9 at j = 2731: u = 675 + 2731*1024 = 2797219, B = 1611198226, arrivals 118/156. -/
theorem cell9_arrivals :
    iter 118 1611198226 = 1 ∧ iter 156 14500784033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1611198226 ↔ P 14500784033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 1611198226 = iter 155 14500784033 := by
  decide +kernel
/-- Cell 10 at j = 2731: u = 163 + 2731*2048 = 5593251, B = 3221712658, arrivals 81/157. -/
theorem cell10_arrivals :
    iter 81 3221712658 = 1 ∧ iter 157 28995413921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3221712658 ↔ P 28995413921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 2. -/
theorem cell10_meet : iter 156 3221712658 = iter 156 28995413921 := by
  decide +kernel
/-- Cell 11 at j = 2731: u = 1187 + 2731*4096 = 11187363, B = 6443921170, arrivals 204/204. -/
theorem cell11_arrivals :
    iter 204 6443921170 = 1 ∧ iter 204 57995290529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6443921170 ↔ P 57995290529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 128, value 587. -/
theorem cell11_meet : iter 128 6443921170 = iter 128 57995290529 := by
  decide +kernel
/-- Cell 12 at j = 2731: u = 7331 + 2731*8192 = 22379683, B = 12890697490, arrivals 186/186. -/
theorem cell12_arrivals :
    iter 186 12890697490 = 1 ∧ iter 186 116016277409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12890697490 ↔ P 116016277409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 96, value 12980. -/
theorem cell12_meet : iter 96 12890697490 = iter 96 116016277409 := by
  decide +kernel
/-- Cell 13 at j = 2731: u = 3235 + 2731*16384 = 44747939, B = 25774812946, arrivals 130/168. -/
theorem cell13_arrivals :
    iter 130 25774812946 = 1 ∧ iter 168 231973316513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25774812946 ↔ P 231973316513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 25774812946 = iter 167 231973316513 := by
  decide +kernel
/-- Cell 14 at j = 2731: u = 11427 + 2731*32768 = 89500835, B = 51552481042, arrivals 207/188. -/
theorem cell14_arrivals :
    iter 207 51552481042 = 1 ∧ iter 188 463972329377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51552481042 ↔ P 463972329377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51552481042 ≠ iter k 463972329377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2731: u = 27811 + 2731*131072 = 357985443, B = 206199615250, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 206199615250 = 1 ∧ iter 133 1855796537249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206199615250 ↔ P 1855796537249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 18163964. -/
theorem cell16_meet : iter 42 206199615250 = iter 42 1855796537249 := by
  decide +kernel
/-- Cell 17 at j = 2731: u = 224419 + 2731*262144 = 716139683, B = 412496457490, arrivals 107/186. -/
theorem cell17_arrivals :
    iter 107 412496457490 = 1 ∧ iter 186 3712468117409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412496457490 ↔ P 3712468117409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 412496457490 ≠ iter k 3712468117409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2731: u = 93347 + 2731*524288 = 1431923875, B = 824788152082, arrivals 89/173. -/
theorem cell18_arrivals :
    iter 89 824788152082 = 1 ∧ iter 173 7423093368737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824788152082 ↔ P 7423093368737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 172, value 2. -/
theorem cell18_meet : iter 172 824788152082 = iter 172 7423093368737 := by
  decide +kernel
/-- Cell 28 at j = 2731: u = 409824419 + 2731*452984832 = 1237511400611, B = 712806566752018, arrivals 132/132. -/
theorem cell28_arrivals :
    iter 132 712806566752018 = 1 ∧ iter 132 6415259100768161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712806566752018 ↔ P 6415259100768161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 1396921664. -/
theorem cell28_meet : iter 57 712806566752018 = iter 57 6415259100768161 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2731: [2, 4, 6, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12588562 ≠ iter k 113297057 ∧
    iter k 50348818 ≠ iter k 453139361 ∧
    iter k 201408274 ≠ iter k 1812674465 ∧
    iter k 51552481042 ≠ iter k 463972329377 ∧
    iter k 412496457490 ≠ iter k 3712468117409 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2731

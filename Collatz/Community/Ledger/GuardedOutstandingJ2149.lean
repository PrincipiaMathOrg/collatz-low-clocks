set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2149.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2149, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2149 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2149.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2149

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










/-- Cell 0 at j = 2149: u = 0 + 2149*2 = 4298, B = 2475730, arrivals 96/96. -/
theorem cell0_arrivals :
    iter 96 2475730 = 1 ∧ iter 96 22281569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2475730 ↔ P 22281569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 132338. -/
theorem cell0_meet : iter 28 2475730 = iter 28 22281569 := by
  decide +kernel
/-- Cell 1 at j = 2149: u = 1 + 2149*4 = 8597, B = 4951954, arrivals 143/154. -/
theorem cell1_arrivals :
    iter 143 4951954 = 1 ∧ iter 154 44567585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4951954 ↔ P 44567585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4951954 ≠ iter k 44567585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2149: u = 7 + 2149*8 = 17199, B = 9906706, arrivals 128/128. -/
theorem cell2_arrivals :
    iter 128 9906706 = 1 ∧ iter 128 89160353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9906706 ↔ P 89160353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 502661. -/
theorem cell2_meet : iter 36 9906706 = iter 36 89160353 := by
  decide +kernel
/-- Cell 3 at j = 2149: u = 11 + 2149*16 = 34395, B = 19811602, arrivals 156/156. -/
theorem cell3_arrivals :
    iter 156 19811602 = 1 ∧ iter 156 178304417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19811602 ↔ P 178304417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 61, value 15923. -/
theorem cell3_meet : iter 61 19811602 = iter 61 178304417 := by
  decide +kernel
/-- Cell 4 at j = 2149: u = 19 + 2149*32 = 68787, B = 39621394, arrivals 127/146. -/
theorem cell4_arrivals :
    iter 127 39621394 = 1 ∧ iter 146 356592545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39621394 ↔ P 356592545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39621394 ≠ iter k 356592545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2149: u = 3 + 2149*64 = 137539, B = 79222546, arrivals 131/131. -/
theorem cell5_arrivals :
    iter 131 79222546 = 1 ∧ iter 131 713002913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79222546 ↔ P 713002913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 40699523. -/
theorem cell5_meet : iter 39 79222546 = iter 39 713002913 := by
  decide +kernel
/-- Cell 6 at j = 2149: u = 99 + 2149*128 = 275171, B = 158498578, arrivals 159/159. -/
theorem cell6_arrivals :
    iter 159 158498578 = 1 ∧ iter 159 1426487201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158498578 ↔ P 1426487201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 82, value 1196. -/
theorem cell6_meet : iter 82 158498578 = iter 82 1426487201 := by
  decide +kernel
/-- Cell 7 at j = 2149: u = 35 + 2149*256 = 550179, B = 316903186, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 316903186 = 1 ∧ iter 149 2852128673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316903186 ↔ P 2852128673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 1588097. -/
theorem cell7_meet : iter 33 316903186 = iter 33 2852128673 := by
  decide +kernel
/-- Cell 8 at j = 2149: u = 419 + 2149*512 = 1100707, B = 634007314, arrivals 104/161. -/
theorem cell8_arrivals :
    iter 104 634007314 = 1 ∧ iter 161 5706065825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634007314 ↔ P 5706065825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 634007314 ≠ iter k 5706065825 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2149: u = 675 + 2149*1024 = 2201251, B = 1267920658, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1267920658 = 1 ∧ iter 135 11411285921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1267920658 ↔ P 11411285921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 30122327. -/
theorem cell9_meet : iter 26 1267920658 = iter 26 11411285921 := by
  decide +kernel
/-- Cell 10 at j = 2149: u = 163 + 2149*2048 = 4401315, B = 2535157522, arrivals 106/144. -/
theorem cell10_arrivals :
    iter 106 2535157522 = 1 ∧ iter 144 22816417697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2535157522 ↔ P 22816417697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2535157522 = iter 143 22816417697 := by
  decide +kernel
/-- Cell 11 at j = 2149: u = 1187 + 2149*4096 = 8803491, B = 5070810898, arrivals 134/107. -/
theorem cell11_arrivals :
    iter 134 5070810898 = 1 ∧ iter 107 45637298081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5070810898 ↔ P 45637298081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5070810898 ≠ iter k 45637298081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2149: u = 7331 + 2149*8192 = 17611939, B = 10144476946, arrivals 257/154. -/
theorem cell12_arrivals :
    iter 257 10144476946 = 1 ∧ iter 154 91300292513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10144476946 ↔ P 91300292513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10144476946 ≠ iter k 91300292513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2149: u = 3235 + 2149*16384 = 35212451, B = 20282371858, arrivals 93/139. -/
theorem cell13_arrivals :
    iter 93 20282371858 = 1 ∧ iter 139 182541346721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20282371858 ↔ P 182541346721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 138, value 2. -/
theorem cell13_meet : iter 138 20282371858 = iter 138 182541346721 := by
  decide +kernel
/-- Cell 14 at j = 2149: u = 11427 + 2149*32768 = 70429859, B = 40567598866, arrivals 137/137. -/
theorem cell14_arrivals :
    iter 137 40567598866 = 1 ∧ iter 137 365108389793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40567598866 ↔ P 365108389793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 1908056. -/
theorem cell14_meet : iter 54 40567598866 = iter 54 365108389793 := by
  decide +kernel
/-- Cell 16 at j = 2149: u = 27811 + 2149*131072 = 281701539, B = 162260086546, arrivals 207/158. -/
theorem cell16_arrivals :
    iter 207 162260086546 = 1 ∧ iter 158 1460340778913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162260086546 ↔ P 1460340778913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 162260086546 ≠ iter k 1460340778913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2149: u = 224419 + 2149*262144 = 563571875, B = 324617400082, arrivals 140/262. -/
theorem cell17_arrivals :
    iter 140 324617400082 = 1 ∧ iter 262 2921556600737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324617400082 ↔ P 2921556600737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 261, value 2. -/
theorem cell17_meet : iter 261 324617400082 = iter 261 2921556600737 := by
  decide +kernel
/-- Cell 18 at j = 2149: u = 93347 + 2149*524288 = 1126788259, B = 649030037266, arrivals 228/198. -/
theorem cell18_arrivals :
    iter 228 649030037266 = 1 ∧ iter 198 5841270335393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649030037266 ↔ P 5841270335393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 227, value 2. -/
theorem cell18_meet : iter 227 649030037266 = iter 227 5841270335393 := by
  decide +kernel
/-- Cell 28 at j = 2149: u = 409824419 + 2149*452984832 = 973874228387, B = 560951555550994, arrivals 260/165. -/
theorem cell28_arrivals :
    iter 260 560951555550994 = 1 ∧ iter 165 5048563999958945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560951555550994 ↔ P 5048563999958945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 560951555550994 ≠ iter k 5048563999958945 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2149: [1, 4, 8, 11, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4951954 ≠ iter k 44567585 ∧
    iter k 39621394 ≠ iter k 356592545 ∧
    iter k 634007314 ≠ iter k 5706065825 ∧
    iter k 5070810898 ≠ iter k 45637298081 ∧
    iter k 10144476946 ≠ iter k 91300292513 ∧
    iter k 162260086546 ≠ iter k 1460340778913 ∧
    iter k 560951555550994 ≠ iter k 5048563999958945 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2149

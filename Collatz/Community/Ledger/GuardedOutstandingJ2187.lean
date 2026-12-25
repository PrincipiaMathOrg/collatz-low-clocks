set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2187.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2187, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2187 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2187.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2187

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










/-- Cell 0 at j = 2187: u = 0 + 2187*2 = 4374, B = 2519506, arrivals 96/161. -/
theorem cell0_arrivals :
    iter 96 2519506 = 1 ∧ iter 161 22675553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2519506 ↔ P 22675553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2519506 ≠ iter k 22675553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2187: u = 1 + 2187*4 = 8749, B = 5039506, arrivals 97/162. -/
theorem cell1_arrivals :
    iter 97 5039506 = 1 ∧ iter 162 45355553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5039506 ↔ P 45355553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5039506 ≠ iter k 45355553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2187: u = 7 + 2187*8 = 17503, B = 10081810, arrivals 163/98. -/
theorem cell2_arrivals :
    iter 163 10081810 = 1 ∧ iter 98 90736289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10081810 ↔ P 90736289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10081810 ≠ iter k 90736289 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2187: u = 11 + 2187*16 = 35003, B = 20161810, arrivals 80/164. -/
theorem cell3_arrivals :
    iter 80 20161810 = 1 ∧ iter 164 181456289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20161810 ↔ P 181456289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 20161810 = iter 163 181456289 := by
  decide +kernel
/-- Cell 4 at j = 2187: u = 19 + 2187*32 = 70003, B = 40321810, arrivals 165/230. -/
theorem cell4_arrivals :
    iter 165 40321810 = 1 ∧ iter 230 362896289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40321810 ↔ P 362896289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40321810 ≠ iter k 362896289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2187: u = 3 + 2187*64 = 139971, B = 80623378, arrivals 112/112. -/
theorem cell5_arrivals :
    iter 112 80623378 = 1 ∧ iter 112 725610401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80623378 ↔ P 725610401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 82, value 5474. -/
theorem cell5_meet : iter 82 80623378 = iter 82 725610401 := by
  decide +kernel
/-- Cell 6 at j = 2187: u = 99 + 2187*128 = 280035, B = 161300242, arrivals 186/140. -/
theorem cell6_arrivals :
    iter 186 161300242 = 1 ∧ iter 140 1451702177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161300242 ↔ P 1451702177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 185, value 2. -/
theorem cell6_meet : iter 185 161300242 = iter 185 1451702177 := by
  decide +kernel
/-- Cell 7 at j = 2187: u = 35 + 2187*256 = 559907, B = 322506514, arrivals 114/160. -/
theorem cell7_arrivals :
    iter 114 322506514 = 1 ∧ iter 160 2902558625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322506514 ↔ P 2902558625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 159, value 2. -/
theorem cell7_meet : iter 159 322506514 = iter 159 2902558625 := by
  decide +kernel
/-- Cell 8 at j = 2187: u = 419 + 2187*512 = 1120163, B = 645213970, arrivals 104/115. -/
theorem cell8_arrivals :
    iter 104 645213970 = 1 ∧ iter 115 5806925729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645213970 ↔ P 5806925729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 645213970 ≠ iter k 5806925729 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2187: u = 675 + 2187*1024 = 2240163, B = 1290333970, arrivals 113/86. -/
theorem cell9_arrivals :
    iter 113 1290333970 = 1 ∧ iter 86 11613005729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1290333970 ↔ P 11613005729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1290333970 ≠ iter k 11613005729 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2187: u = 163 + 2187*2048 = 4479139, B = 2579984146, arrivals 236/152. -/
theorem cell10_arrivals :
    iter 236 2579984146 = 1 ∧ iter 152 23219857313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2579984146 ↔ P 23219857313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 235, value 2. -/
theorem cell10_meet : iter 235 2579984146 = iter 235 23219857313 := by
  decide +kernel
/-- Cell 11 at j = 2187: u = 1187 + 2187*4096 = 8959139, B = 5160464146, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 5160464146 = 1 ∧ iter 118 46444177313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5160464146 ↔ P 46444177313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 88, value 5474. -/
theorem cell11_meet : iter 88 5160464146 = iter 88 46444177313 := by
  decide +kernel
/-- Cell 12 at j = 2187: u = 7331 + 2187*8192 = 17923235, B = 10323783442, arrivals 173/173. -/
theorem cell12_arrivals :
    iter 173 10323783442 = 1 ∧ iter 173 92914050977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10323783442 ↔ P 92914050977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 47, value 6905864. -/
theorem cell12_meet : iter 47 10323783442 = iter 47 92914050977 := by
  decide +kernel
/-- Cell 13 at j = 2187: u = 3235 + 2187*16384 = 35835043, B = 20640984850, arrivals 174/174. -/
theorem cell13_arrivals :
    iter 174 20640984850 = 1 ∧ iter 174 185768863649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20640984850 ↔ P 185768863649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 82, value 17300. -/
theorem cell13_meet : iter 82 20640984850 = iter 82 185768863649 := by
  decide +kernel
/-- Cell 14 at j = 2187: u = 11427 + 2187*32768 = 71675043, B = 41284824850, arrivals 297/148. -/
theorem cell14_arrivals :
    iter 297 41284824850 = 1 ∧ iter 148 371563423649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41284824850 ↔ P 371563423649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41284824850 ≠ iter k 371563423649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2187: u = 27811 + 2187*131072 = 286682275, B = 165128990482, arrivals 177/112. -/
theorem cell16_arrivals :
    iter 177 165128990482 = 1 ∧ iter 112 1486160914337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165128990482 ↔ P 1486160914337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 165128990482 ≠ iter k 1486160914337 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2187: u = 224419 + 2187*262144 = 573533347, B = 330355207954, arrivals 151/208. -/
theorem cell17_arrivals :
    iter 151 330355207954 = 1 ∧ iter 208 2973196871585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330355207954 ↔ P 2973196871585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 330355207954 ≠ iter k 2973196871585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2187: u = 93347 + 2187*524288 = 1146711203, B = 660505653010, arrivals 171/160. -/
theorem cell18_arrivals :
    iter 171 660505653010 = 1 ∧ iter 160 5944550877089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660505653010 ↔ P 5944550877089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 660505653010 ≠ iter k 5944550877089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2187: u = 409824419 + 2187*452984832 = 991087652003, B = 570866487553810, arrivals 179/195. -/
theorem cell28_arrivals :
    iter 179 570866487553810 = 1 ∧ iter 195 5137798387984289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570866487553810 ↔ P 5137798387984289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 194, value 2. -/
theorem cell28_meet : iter 194 570866487553810 = iter 194 5137798387984289 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2187: [0, 1, 2, 4, 8, 9, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2519506 ≠ iter k 22675553 ∧
    iter k 5039506 ≠ iter k 45355553 ∧
    iter k 10081810 ≠ iter k 90736289 ∧
    iter k 40321810 ≠ iter k 362896289 ∧
    iter k 645213970 ≠ iter k 5806925729 ∧
    iter k 1290333970 ≠ iter k 11613005729 ∧
    iter k 41284824850 ≠ iter k 371563423649 ∧
    iter k 165128990482 ≠ iter k 1486160914337 ∧
    iter k 330355207954 ≠ iter k 2973196871585 ∧
    iter k 660505653010 ≠ iter k 5944550877089 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2187

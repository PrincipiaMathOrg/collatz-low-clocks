set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1190.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1190, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1190 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1190.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1190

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










/-- Cell 0 at j = 1190: u = 0 + 1190*2 = 2380, B = 1370962, arrivals 168/157. -/
theorem cell0_arrivals :
    iter 168 1370962 = 1 ∧ iter 157 12338657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1370962 ↔ P 12338657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1370962 ≠ iter k 12338657 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1190: u = 1 + 1190*4 = 4761, B = 2742418, arrivals 58/131. -/
theorem cell1_arrivals :
    iter 58 2742418 = 1 ∧ iter 131 24681761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2742418 ↔ P 24681761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2742418 ≠ iter k 24681761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1190: u = 7 + 1190*8 = 9527, B = 5487634, arrivals 67/140. -/
theorem cell2_arrivals :
    iter 67 5487634 = 1 ∧ iter 140 49388705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5487634 ↔ P 49388705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5487634 ≠ iter k 49388705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1190: u = 11 + 1190*16 = 19051, B = 10973458, arrivals 95/152. -/
theorem cell3_arrivals :
    iter 95 10973458 = 1 ∧ iter 152 98761121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10973458 ↔ P 98761121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10973458 ≠ iter k 98761121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1190: u = 19 + 1190*32 = 38099, B = 21945106, arrivals 134/172. -/
theorem cell4_arrivals :
    iter 134 21945106 = 1 ∧ iter 172 197505953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21945106 ↔ P 197505953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 21945106 = iter 171 197505953 := by
  decide +kernel
/-- Cell 5 at j = 1190: u = 3 + 1190*64 = 76163, B = 43869970, arrivals 162/162. -/
theorem cell5_arrivals :
    iter 162 43869970 = 1 ∧ iter 162 394829729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43869970 ↔ P 394829729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 5558564. -/
theorem cell5_meet : iter 22 43869970 = iter 22 394829729 := by
  decide +kernel
/-- Cell 6 at j = 1190: u = 99 + 1190*128 = 152419, B = 87793426, arrivals 155/117. -/
theorem cell6_arrivals :
    iter 155 87793426 = 1 ∧ iter 117 790140833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87793426 ↔ P 790140833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 87793426 = iter 154 790140833 := by
  decide +kernel
/-- Cell 7 at j = 1190: u = 35 + 1190*256 = 304675, B = 175492882, arrivals 164/137. -/
theorem cell7_arrivals :
    iter 164 175492882 = 1 ∧ iter 137 1579435937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175492882 ↔ P 1579435937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 175492882 ≠ iter k 1579435937 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1190: u = 419 + 1190*512 = 609699, B = 351186706, arrivals 119/138. -/
theorem cell8_arrivals :
    iter 119 351186706 = 1 ∧ iter 138 3160680353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351186706 ↔ P 3160680353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 351186706 ≠ iter k 3160680353 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1190: u = 675 + 1190*1024 = 1219235, B = 702279442, arrivals 177/150. -/
theorem cell9_arrivals :
    iter 177 702279442 = 1 ∧ iter 150 6320514977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702279442 ↔ P 6320514977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 702279442 ≠ iter k 6320514977 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1190: u = 163 + 1190*2048 = 2437283, B = 1403875090, arrivals 105/121. -/
theorem cell10_arrivals :
    iter 105 1403875090 = 1 ∧ iter 121 12634875809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1403875090 ↔ P 12634875809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 120, value 2. -/
theorem cell10_meet : iter 120 1403875090 = iter 120 12634875809 := by
  decide +kernel
/-- Cell 11 at j = 1190: u = 1187 + 1190*4096 = 4875427, B = 2808246034, arrivals 168/152. -/
theorem cell11_arrivals :
    iter 168 2808246034 = 1 ∧ iter 152 25274214305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2808246034 ↔ P 25274214305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 2808246034 = iter 167 25274214305 := by
  decide +kernel
/-- Cell 12 at j = 1190: u = 7331 + 1190*8192 = 9755811, B = 5619347218, arrivals 104/199. -/
theorem cell12_arrivals :
    iter 104 5619347218 = 1 ∧ iter 199 50574124961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5619347218 ↔ P 50574124961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5619347218 ≠ iter k 50574124961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1190: u = 3235 + 1190*16384 = 19500195, B = 11232112402, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 11232112402 = 1 ∧ iter 181 101089011617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11232112402 ↔ P 101089011617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 85, value 31772. -/
theorem cell13_meet : iter 85 11232112402 = iter 85 101089011617 := by
  decide +kernel
/-- Cell 14 at j = 1190: u = 11427 + 1190*32768 = 39005347, B = 22467079954, arrivals 109/266. -/
theorem cell14_arrivals :
    iter 109 22467079954 = 1 ∧ iter 266 202203719585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22467079954 ↔ P 202203719585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22467079954 ≠ iter k 202203719585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1190: u = 27811 + 1190*131072 = 156003491, B = 89858010898, arrivals 184/141. -/
theorem cell16_arrivals :
    iter 184 89858010898 = 1 ∧ iter 141 808722098081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89858010898 ↔ P 808722098081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 89858010898 ≠ iter k 808722098081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1190: u = 224419 + 1190*262144 = 312175779, B = 179813248786, arrivals 109/128. -/
theorem cell17_arrivals :
    iter 109 179813248786 = 1 ∧ iter 128 1618319239073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179813248786 ↔ P 1618319239073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 179813248786 ≠ iter k 1618319239073 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1190: u = 93347 + 1190*524288 = 623996067, B = 359421734674, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 359421734674 = 1 ∧ iter 175 3234795612065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359421734674 ↔ P 3234795612065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 153, value 173. -/
theorem cell18_meet : iter 153 359421734674 = iter 153 3234795612065 := by
  decide +kernel
/-- Cell 28 at j = 1190: u = 409824419 + 1190*452984832 = 539461774499, B = 310729982111506, arrivals 245/340. -/
theorem cell28_arrivals :
    iter 245 310729982111506 = 1 ∧ iter 340 2796569839003553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310729982111506 ↔ P 2796569839003553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 310729982111506 ≠ iter k 2796569839003553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 1190: [0, 1, 2, 3, 7, 8, 9, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1370962 ≠ iter k 12338657 ∧
    iter k 2742418 ≠ iter k 24681761 ∧
    iter k 5487634 ≠ iter k 49388705 ∧
    iter k 10973458 ≠ iter k 98761121 ∧
    iter k 175492882 ≠ iter k 1579435937 ∧
    iter k 351186706 ≠ iter k 3160680353 ∧
    iter k 702279442 ≠ iter k 6320514977 ∧
    iter k 5619347218 ≠ iter k 50574124961 ∧
    iter k 22467079954 ≠ iter k 202203719585 ∧
    iter k 89858010898 ≠ iter k 808722098081 ∧
    iter k 179813248786 ≠ iter k 1618319239073 ∧
    iter k 310729982111506 ≠ iter k 2796569839003553 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1190

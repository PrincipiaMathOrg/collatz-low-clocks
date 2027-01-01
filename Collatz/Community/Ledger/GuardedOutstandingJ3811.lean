set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3811.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3811, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3811 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3811.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3811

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










/-- Cell 0 at j = 3811: u = 0 + 3811*2 = 7622, B = 4390354, arrivals 119/214. -/
theorem cell0_arrivals :
    iter 119 4390354 = 1 ∧ iter 214 39513185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4390354 ↔ P 39513185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4390354 ≠ iter k 39513185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3811: u = 1 + 3811*4 = 15245, B = 8781202, arrivals 66/120. -/
theorem cell1_arrivals :
    iter 66 8781202 = 1 ∧ iter 120 79030817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8781202 ↔ P 79030817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8781202 = iter 119 79030817 := by
  decide +kernel
/-- Cell 2 at j = 3811: u = 7 + 3811*8 = 30495, B = 17565202, arrivals 86/102. -/
theorem cell2_arrivals :
    iter 86 17565202 = 1 ∧ iter 102 158086817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17565202 ↔ P 158086817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 17565202 = iter 101 158086817 := by
  decide +kernel
/-- Cell 3 at j = 3811: u = 11 + 3811*16 = 60987, B = 35128594, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 35128594 = 1 ∧ iter 133 316157345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35128594 ↔ P 316157345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 8565203. -/
theorem cell3_meet : iter 48 35128594 = iter 48 316157345 := by
  decide +kernel
/-- Cell 4 at j = 3811: u = 19 + 3811*32 = 121971, B = 70255378, arrivals 104/134. -/
theorem cell4_arrivals :
    iter 104 70255378 = 1 ∧ iter 134 632298401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70255378 ↔ P 632298401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 70255378 = iter 133 632298401 := by
  decide +kernel
/-- Cell 5 at j = 3811: u = 3 + 3811*64 = 243907, B = 140490514, arrivals 235/246. -/
theorem cell5_arrivals :
    iter 235 140490514 = 1 ∧ iter 246 1264414625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140490514 ↔ P 1264414625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140490514 ≠ iter k 1264414625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3811: u = 99 + 3811*128 = 487907, B = 281034514, arrivals 144/152. -/
theorem cell6_arrivals :
    iter 144 281034514 = 1 ∧ iter 152 2529310625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281034514 ↔ P 2529310625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 281034514 = iter 151 2529310625 := by
  decide +kernel
/-- Cell 7 at j = 3811: u = 35 + 3811*256 = 975651, B = 561975058, arrivals 164/221. -/
theorem cell7_arrivals :
    iter 164 561975058 = 1 ∧ iter 221 5057775521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561975058 ↔ P 5057775521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 561975058 ≠ iter k 5057775521 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3811: u = 419 + 3811*512 = 1951651, B = 1124151058, arrivals 92/165. -/
theorem cell8_arrivals :
    iter 92 1124151058 = 1 ∧ iter 165 10117359521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124151058 ↔ P 10117359521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1124151058 ≠ iter k 10117359521 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3811: u = 675 + 3811*1024 = 3903139, B = 2248208146, arrivals 93/250. -/
theorem cell9_arrivals :
    iter 93 2248208146 = 1 ∧ iter 250 20233873313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2248208146 ↔ P 20233873313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2248208146 ≠ iter k 20233873313 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3811: u = 163 + 3811*2048 = 7805091, B = 4495732498, arrivals 140/124. -/
theorem cell10_arrivals :
    iter 140 4495732498 = 1 ∧ iter 124 40461592481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4495732498 ↔ P 40461592481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4495732498 = iter 139 40461592481 := by
  decide +kernel
/-- Cell 11 at j = 3811: u = 1187 + 3811*4096 = 15611043, B = 8991960850, arrivals 168/187. -/
theorem cell11_arrivals :
    iter 168 8991960850 = 1 ∧ iter 187 80927647649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8991960850 ↔ P 80927647649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8991960850 ≠ iter k 80927647649 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3811: u = 7331 + 3811*8192 = 31227043, B = 17986776850, arrivals 142/223. -/
theorem cell12_arrivals :
    iter 142 17986776850 = 1 ∧ iter 223 161880991649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17986776850 ↔ P 161880991649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17986776850 ≠ iter k 161880991649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3811: u = 3235 + 3811*16384 = 62442659, B = 35966971666, arrivals 127/338. -/
theorem cell13_arrivals :
    iter 127 35966971666 = 1 ∧ iter 338 323702744993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35966971666 ↔ P 323702744993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35966971666 ≠ iter k 323702744993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3811: u = 11427 + 3811*32768 = 124890275, B = 71936798482, arrivals 190/225. -/
theorem cell14_arrivals :
    iter 190 71936798482 = 1 ∧ iter 225 647431186337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71936798482 ↔ P 647431186337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71936798482 ≠ iter k 647431186337 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3811: u = 27811 + 3811*131072 = 499543203, B = 287736885010, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 287736885010 = 1 ∧ iter 173 2589631965089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287736885010 ↔ P 2589631965089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 854480144. -/
theorem cell16_meet : iter 29 287736885010 = iter 29 2589631965089 := by
  decide +kernel
/-- Cell 17 at j = 3811: u = 224419 + 3811*262144 = 999255203, B = 575570997010, arrivals 166/174. -/
theorem cell17_arrivals :
    iter 166 575570997010 = 1 ∧ iter 174 5180138973089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575570997010 ↔ P 5180138973089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 575570997010 = iter 173 5180138973089 := by
  decide +kernel
/-- Cell 18 at j = 3811: u = 93347 + 3811*524288 = 1998154915, B = 1150937231122, arrivals 202/132. -/
theorem cell18_arrivals :
    iter 202 1150937231122 = 1 ∧ iter 132 10358435080097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150937231122 ↔ P 10358435080097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1150937231122 = iter 201 10358435080097 := by
  decide +kernel
/-- Cell 28 at j = 3811: u = 409824419 + 3811*452984832 = 1726735019171, B = 994599371042578, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 994599371042578 = 1 ∧ iter 172 8951394339383201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994599371042578 ↔ P 8951394339383201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 166328722262. -/
theorem cell28_meet : iter 49 994599371042578 = iter 49 8951394339383201 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3811: [0, 5, 7, 8, 9, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4390354 ≠ iter k 39513185 ∧
    iter k 140490514 ≠ iter k 1264414625 ∧
    iter k 561975058 ≠ iter k 5057775521 ∧
    iter k 1124151058 ≠ iter k 10117359521 ∧
    iter k 2248208146 ≠ iter k 20233873313 ∧
    iter k 8991960850 ≠ iter k 80927647649 ∧
    iter k 17986776850 ≠ iter k 161880991649 ∧
    iter k 35966971666 ≠ iter k 323702744993 ∧
    iter k 71936798482 ≠ iter k 647431186337 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3811

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1758.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1758, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1758 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1758.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1758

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










/-- Cell 0 at j = 1758: u = 0 + 1758*2 = 3516, B = 2025298, arrivals 143/91. -/
theorem cell0_arrivals :
    iter 143 2025298 = 1 ∧ iter 91 18227681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2025298 ↔ P 18227681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 2025298 = iter 142 18227681 := by
  decide +kernel
/-- Cell 1 at j = 1758: u = 1 + 1758*4 = 7033, B = 4051090, arrivals 141/95. -/
theorem cell1_arrivals :
    iter 141 4051090 = 1 ∧ iter 95 36459809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4051090 ↔ P 36459809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 4051090 = iter 140 36459809 := by
  decide +kernel
/-- Cell 2 at j = 1758: u = 7 + 1758*8 = 14071, B = 8104978, arrivals 150/169. -/
theorem cell2_arrivals :
    iter 150 8104978 = 1 ∧ iter 169 72944801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8104978 ↔ P 72944801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8104978 ≠ iter k 72944801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1758: u = 11 + 1758*16 = 28139, B = 16208146, arrivals 162/162. -/
theorem cell3_arrivals :
    iter 162 16208146 = 1 ∧ iter 162 145873313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16208146 ↔ P 145873313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 2222966. -/
theorem cell3_meet : iter 52 16208146 = iter 52 145873313 := by
  decide +kernel
/-- Cell 4 at j = 1758: u = 19 + 1758*32 = 56275, B = 32414482, arrivals 133/133. -/
theorem cell4_arrivals :
    iter 133 32414482 = 1 ∧ iter 133 291730337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32414482 ↔ P 291730337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 8930. -/
theorem cell4_meet : iter 99 32414482 = iter 99 291730337 := by
  decide +kernel
/-- Cell 5 at j = 1758: u = 3 + 1758*64 = 112515, B = 64808722, arrivals 199/199. -/
theorem cell5_arrivals :
    iter 199 64808722 = 1 ∧ iter 199 583278497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64808722 ↔ P 583278497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 9238070. -/
theorem cell5_meet : iter 25 64808722 = iter 25 583278497 := by
  decide +kernel
/-- Cell 6 at j = 1758: u = 99 + 1758*128 = 225123, B = 129670930, arrivals 127/135. -/
theorem cell6_arrivals :
    iter 127 129670930 = 1 ∧ iter 135 1167038369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129670930 ↔ P 1167038369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 134, value 2. -/
theorem cell6_meet : iter 134 129670930 = iter 134 1167038369 := by
  decide +kernel
/-- Cell 7 at j = 1758: u = 35 + 1758*256 = 450083, B = 259247890, arrivals 155/109. -/
theorem cell7_arrivals :
    iter 155 259247890 = 1 ∧ iter 109 2333231009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259247890 ↔ P 2333231009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 154, value 2. -/
theorem cell7_meet : iter 154 259247890 = iter 154 2333231009 := by
  decide +kernel
/-- Cell 8 at j = 1758: u = 419 + 1758*512 = 900515, B = 518696722, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 518696722 = 1 ∧ iter 137 4668270497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518696722 ↔ P 4668270497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 58419272. -/
theorem cell8_meet : iter 19 518696722 = iter 19 4668270497 := by
  decide +kernel
/-- Cell 9 at j = 1758: u = 675 + 1758*1024 = 1800867, B = 1037299474, arrivals 103/203. -/
theorem cell9_arrivals :
    iter 103 1037299474 = 1 ∧ iter 203 9335695265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037299474 ↔ P 9335695265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 202, value 2. -/
theorem cell9_meet : iter 202 1037299474 = iter 202 9335695265 := by
  decide +kernel
/-- Cell 10 at j = 1758: u = 163 + 1758*2048 = 3600547, B = 2073915154, arrivals 169/139. -/
theorem cell10_arrivals :
    iter 169 2073915154 = 1 ∧ iter 139 18665236385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2073915154 ↔ P 18665236385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 2073915154 = iter 168 18665236385 := by
  decide +kernel
/-- Cell 11 at j = 1758: u = 1187 + 1758*4096 = 7201955, B = 4148326162, arrivals 243/132. -/
theorem cell11_arrivals :
    iter 243 4148326162 = 1 ∧ iter 132 37334935457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4148326162 ↔ P 37334935457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4148326162 ≠ iter k 37334935457 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1758: u = 7331 + 1758*8192 = 14408867, B = 8299507474, arrivals 133/141. -/
theorem cell12_arrivals :
    iter 133 8299507474 = 1 ∧ iter 141 74695567265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8299507474 ↔ P 74695567265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 140, value 2. -/
theorem cell12_meet : iter 140 8299507474 = iter 140 74695567265 := by
  decide +kernel
/-- Cell 13 at j = 1758: u = 3235 + 1758*16384 = 28806307, B = 16592432914, arrivals 172/172. -/
theorem cell13_arrivals :
    iter 172 16592432914 = 1 ∧ iter 172 149331896225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16592432914 ↔ P 149331896225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 90, value 3207392. -/
theorem cell13_meet : iter 90 16592432914 = iter 90 149331896225 := by
  decide +kernel
/-- Cell 14 at j = 1758: u = 11427 + 1758*32768 = 57617571, B = 33187720978, arrivals 105/208. -/
theorem cell14_arrivals :
    iter 105 33187720978 = 1 ∧ iter 208 298689488801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33187720978 ↔ P 298689488801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33187720978 ≠ iter k 298689488801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1758: u = 27811 + 1758*131072 = 230452387, B = 132740574994, arrivals 145/210. -/
theorem cell16_arrivals :
    iter 145 132740574994 = 1 ∧ iter 210 1194665174945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132740574994 ↔ P 1194665174945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 132740574994 ≠ iter k 1194665174945 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1758: u = 224419 + 1758*262144 = 461073571, B = 265578376978, arrivals 165/287. -/
theorem cell17_arrivals :
    iter 165 265578376978 = 1 ∧ iter 287 2390205392801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265578376978 ↔ P 2390205392801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 286, value 2. -/
theorem cell17_meet : iter 286 265578376978 = iter 286 2390205392801 := by
  decide +kernel
/-- Cell 18 at j = 1758: u = 93347 + 1758*524288 = 921791651, B = 530951991058, arrivals 147/269. -/
theorem cell18_arrivals :
    iter 147 530951991058 = 1 ∧ iter 269 4778567919521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530951991058 ↔ P 4778567919521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 268, value 2. -/
theorem cell18_meet : iter 268 530951991058 = iter 268 4778567919521 := by
  decide +kernel
/-- Cell 28 at j = 1758: u = 409824419 + 1758*452984832 = 796757159075, B = 458932123627282, arrivals 293/255. -/
theorem cell28_arrivals :
    iter 293 458932123627282 = 1 ∧ iter 255 4130389112645537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458932123627282 ↔ P 4130389112645537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 292, value 2. -/
theorem cell28_meet : iter 292 458932123627282 = iter 292 4130389112645537 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1758: [2, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8104978 ≠ iter k 72944801 ∧
    iter k 4148326162 ≠ iter k 37334935457 ∧
    iter k 33187720978 ≠ iter k 298689488801 ∧
    iter k 132740574994 ≠ iter k 1194665174945 :=
  ⟨cell2_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1758

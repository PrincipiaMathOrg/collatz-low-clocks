set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3398.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3398, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3398 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3398.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3398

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










/-- Cell 0 at j = 3398: u = 0 + 3398*2 = 6796, B = 3914578, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 3914578 = 1 ∧ iter 103 35231201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3914578 ↔ P 35231201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 67, value 443. -/
theorem cell0_meet : iter 67 3914578 = iter 67 35231201 := by
  decide +kernel
/-- Cell 1 at j = 3398: u = 1 + 3398*4 = 13593, B = 7829650, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 7829650 = 1 ∧ iter 104 70466849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7829650 ↔ P 70466849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 881831. -/
theorem cell1_meet : iter 19 7829650 = iter 19 70466849 := by
  decide +kernel
/-- Cell 2 at j = 3398: u = 7 + 3398*8 = 27191, B = 15662098, arrivals 162/154. -/
theorem cell2_arrivals :
    iter 162 15662098 = 1 ∧ iter 154 140958881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15662098 ↔ P 140958881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15662098 = iter 161 140958881 := by
  decide +kernel
/-- Cell 3 at j = 3398: u = 11 + 3398*16 = 54379, B = 31322386, arrivals 228/144. -/
theorem cell3_arrivals :
    iter 228 31322386 = 1 ∧ iter 144 281901473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31322386 ↔ P 281901473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 227, value 2. -/
theorem cell3_meet : iter 227 31322386 = iter 227 281901473 := by
  decide +kernel
/-- Cell 4 at j = 3398: u = 19 + 3398*32 = 108755, B = 62642962, arrivals 107/145. -/
theorem cell4_arrivals :
    iter 107 62642962 = 1 ∧ iter 145 563786657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62642962 ↔ P 563786657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 62642962 = iter 144 563786657 := by
  decide +kernel
/-- Cell 5 at j = 3398: u = 3 + 3398*64 = 217475, B = 125265682, arrivals 211/211. -/
theorem cell5_arrivals :
    iter 211 125265682 = 1 ∧ iter 211 1127391137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125265682 ↔ P 1127391137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 17855822. -/
theorem cell5_meet : iter 25 125265682 = iter 25 1127391137 := by
  decide +kernel
/-- Cell 6 at j = 3398: u = 99 + 3398*128 = 435043, B = 250584850, arrivals 109/158. -/
theorem cell6_arrivals :
    iter 109 250584850 = 1 ∧ iter 158 2255263649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250584850 ↔ P 2255263649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 250584850 ≠ iter k 2255263649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3398: u = 35 + 3398*256 = 869923, B = 501075730, arrivals 159/110. -/
theorem cell7_arrivals :
    iter 159 501075730 = 1 ∧ iter 110 4509681569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501075730 ↔ P 4509681569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 501075730 ≠ iter k 4509681569 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3398: u = 419 + 3398*512 = 1740195, B = 1002352402, arrivals 122/138. -/
theorem cell8_arrivals :
    iter 122 1002352402 = 1 ∧ iter 138 9021171617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002352402 ↔ P 9021171617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 1002352402 = iter 137 9021171617 := by
  decide +kernel
/-- Cell 9 at j = 3398: u = 675 + 3398*1024 = 3480227, B = 2004610834, arrivals 123/139. -/
theorem cell9_arrivals :
    iter 123 2004610834 = 1 ∧ iter 139 18041497505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2004610834 ↔ P 18041497505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 2004610834 = iter 138 18041497505 := by
  decide +kernel
/-- Cell 10 at j = 3398: u = 163 + 3398*2048 = 6959267, B = 4008537874, arrivals 151/197. -/
theorem cell10_arrivals :
    iter 151 4008537874 = 1 ∧ iter 197 36076840865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4008537874 ↔ P 36076840865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 4008537874 = iter 196 36076840865 := by
  decide +kernel
/-- Cell 11 at j = 3398: u = 1187 + 3398*4096 = 13919395, B = 8017571602, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 8017571602 = 1 ∧ iter 114 72158144417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8017571602 ↔ P 72158144417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 24134285. -/
theorem cell11_meet : iter 48 8017571602 = iter 48 72158144417 := by
  decide +kernel
/-- Cell 12 at j = 3398: u = 7331 + 3398*8192 = 27843747, B = 16037998354, arrivals 172/164. -/
theorem cell12_arrivals :
    iter 172 16037998354 = 1 ∧ iter 164 144341985185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16037998354 ↔ P 144341985185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 16037998354 = iter 171 144341985185 := by
  decide +kernel
/-- Cell 13 at j = 3398: u = 3235 + 3398*16384 = 55676067, B = 32069414674, arrivals 200/295. -/
theorem cell13_arrivals :
    iter 200 32069414674 = 1 ∧ iter 295 288624732065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32069414674 ↔ P 288624732065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32069414674 ≠ iter k 288624732065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3398: u = 11427 + 3398*32768 = 111357091, B = 64141684498, arrivals 144/155. -/
theorem cell14_arrivals :
    iter 144 64141684498 = 1 ∧ iter 155 577275160481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64141684498 ↔ P 577275160481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64141684498 ≠ iter k 577275160481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3398: u = 27811 + 3398*131072 = 445410467, B = 256556429074, arrivals 298/298. -/
theorem cell16_arrivals :
    iter 298 256556429074 = 1 ∧ iter 298 2309007861665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256556429074 ↔ P 2309007861665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 271198271. -/
theorem cell16_meet : iter 40 256556429074 = iter 40 2309007861665 := by
  decide +kernel
/-- Cell 17 at j = 3398: u = 224419 + 3398*262144 = 890989731, B = 513210085138, arrivals 131/150. -/
theorem cell17_arrivals :
    iter 131 513210085138 = 1 ∧ iter 150 4618890766241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513210085138 ↔ P 4618890766241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 513210085138 ≠ iter k 4618890766241 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3398: u = 93347 + 3398*524288 = 1781623971, B = 1026215407378, arrivals 135/170. -/
theorem cell18_arrivals :
    iter 135 1026215407378 = 1 ∧ iter 170 9235938666401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026215407378 ↔ P 9235938666401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1026215407378 ≠ iter k 9235938666401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3398: u = 409824419 + 3398*452984832 = 1539652283555, B = 886839715327762, arrivals 140/275. -/
theorem cell28_arrivals :
    iter 140 886839715327762 = 1 ∧ iter 275 7981557437949857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886839715327762 ↔ P 7981557437949857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 886839715327762 ≠ iter k 7981557437949857 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3398: [6, 7, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 250584850 ≠ iter k 2255263649 ∧
    iter k 501075730 ≠ iter k 4509681569 ∧
    iter k 32069414674 ≠ iter k 288624732065 ∧
    iter k 64141684498 ≠ iter k 577275160481 ∧
    iter k 513210085138 ≠ iter k 4618890766241 ∧
    iter k 1026215407378 ≠ iter k 9235938666401 ∧
    iter k 886839715327762 ≠ iter k 7981557437949857 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3398

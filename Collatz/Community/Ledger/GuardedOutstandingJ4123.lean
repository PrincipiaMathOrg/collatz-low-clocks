set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4123.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4123, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4123 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4123.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4123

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










/-- Cell 0 at j = 4123: u = 0 + 4123*2 = 8246, B = 4749778, arrivals 192/192. -/
theorem cell0_arrivals :
    iter 192 4749778 = 1 ∧ iter 192 42748001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4749778 ↔ P 42748001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 94, value 1550. -/
theorem cell0_meet : iter 94 4749778 = iter 94 42748001 := by
  decide +kernel
/-- Cell 1 at j = 4123: u = 1 + 4123*4 = 16493, B = 9500050, arrivals 117/71. -/
theorem cell1_arrivals :
    iter 117 9500050 = 1 ∧ iter 71 85500449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9500050 ↔ P 85500449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 116, value 2. -/
theorem cell1_meet : iter 116 9500050 = iter 116 85500449 := by
  decide +kernel
/-- Cell 2 at j = 4123: u = 7 + 4123*8 = 32991, B = 19002898, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 19002898 = 1 ∧ iter 102 171026081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19002898 ↔ P 171026081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 24, value 200648. -/
theorem cell2_meet : iter 24 19002898 = iter 24 171026081 := by
  decide +kernel
/-- Cell 3 at j = 4123: u = 11 + 4123*16 = 65979, B = 38003986, arrivals 119/195. -/
theorem cell3_arrivals :
    iter 119 38003986 = 1 ∧ iter 195 342035873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38003986 ↔ P 342035873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 38003986 = iter 194 342035873 := by
  decide +kernel
/-- Cell 4 at j = 4123: u = 19 + 4123*32 = 131955, B = 76006162, arrivals 74/215. -/
theorem cell4_arrivals :
    iter 74 76006162 = 1 ∧ iter 215 684055457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76006162 ↔ P 684055457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76006162 ≠ iter k 684055457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4123: u = 3 + 4123*64 = 263875, B = 151992082, arrivals 151/159. -/
theorem cell5_arrivals :
    iter 151 151992082 = 1 ∧ iter 159 1367928737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151992082 ↔ P 1367928737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 151992082 = iter 158 1367928737 := by
  decide +kernel
/-- Cell 6 at j = 4123: u = 99 + 4123*128 = 527843, B = 304037650, arrivals 206/190. -/
theorem cell6_arrivals :
    iter 206 304037650 = 1 ∧ iter 190 2736338849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304037650 ↔ P 2736338849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 205, value 2. -/
theorem cell6_meet : iter 205 304037650 = iter 205 2736338849 := by
  decide +kernel
/-- Cell 7 at j = 4123: u = 35 + 4123*256 = 1055523, B = 607981330, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 607981330 = 1 ∧ iter 199 5471831969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607981330 ↔ P 5471831969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 1039966067. -/
theorem cell7_meet : iter 23 607981330 = iter 23 5471831969 := by
  decide +kernel
/-- Cell 8 at j = 4123: u = 419 + 4123*512 = 2111395, B = 1216163602, arrivals 78/246. -/
theorem cell8_arrivals :
    iter 78 1216163602 = 1 ∧ iter 246 10945472417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216163602 ↔ P 10945472417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 245, value 2. -/
theorem cell8_meet : iter 245 1216163602 = iter 245 10945472417 := by
  decide +kernel
/-- Cell 9 at j = 4123: u = 675 + 4123*1024 = 4222627, B = 2432233234, arrivals 125/163. -/
theorem cell9_arrivals :
    iter 125 2432233234 = 1 ∧ iter 163 21890099105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2432233234 ↔ P 21890099105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 2432233234 = iter 162 21890099105 := by
  decide +kernel
/-- Cell 10 at j = 4123: u = 163 + 4123*2048 = 8444067, B = 4863782674, arrivals 80/156. -/
theorem cell10_arrivals :
    iter 80 4863782674 = 1 ∧ iter 156 43774044065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4863782674 ↔ P 43774044065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 4863782674 = iter 155 43774044065 := by
  decide +kernel
/-- Cell 11 at j = 4123: u = 1187 + 4123*4096 = 16888995, B = 9728061202, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 9728061202 = 1 ∧ iter 127 87552550817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9728061202 ↔ P 87552550817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 195000851. -/
theorem cell11_meet : iter 31 9728061202 = iter 31 87552550817 := by
  decide +kernel
/-- Cell 12 at j = 4123: u = 7331 + 4123*8192 = 33782947, B = 19458977554, arrivals 96/147. -/
theorem cell12_arrivals :
    iter 96 19458977554 = 1 ∧ iter 147 175130797985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19458977554 ↔ P 175130797985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19458977554 ≠ iter k 175130797985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4123: u = 3235 + 4123*16384 = 67554467, B = 38911373074, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 38911373074 = 1 ∧ iter 159 350202357665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38911373074 ↔ P 350202357665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 79, value 86960. -/
theorem cell13_meet : iter 79 38911373074 = iter 79 350202357665 := by
  decide +kernel
/-- Cell 14 at j = 4123: u = 11427 + 4123*32768 = 135113891, B = 77825601298, arrivals 225/225. -/
theorem cell14_arrivals :
    iter 225 77825601298 = 1 ∧ iter 225 700430411681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77825601298 ↔ P 700430411681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 101, value 66113. -/
theorem cell14_meet : iter 101 77825601298 = iter 101 700430411681 := by
  decide +kernel
/-- Cell 16 at j = 4123: u = 27811 + 4123*131072 = 540437667, B = 311292096274, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 311292096274 = 1 ∧ iter 162 2801628866465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311292096274 ↔ P 2801628866465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 616287377. -/
theorem cell16_meet : iter 28 311292096274 = iter 28 2801628866465 := by
  decide +kernel
/-- Cell 17 at j = 4123: u = 224419 + 4123*262144 = 1081044131, B = 622681419538, arrivals 152/198. -/
theorem cell17_arrivals :
    iter 152 622681419538 = 1 ∧ iter 198 5604132775841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622681419538 ↔ P 5604132775841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 622681419538 = iter 197 5604132775841 := by
  decide +kernel
/-- Cell 18 at j = 4123: u = 93347 + 4123*524288 = 2161732771, B = 1245158076178, arrivals 229/237. -/
theorem cell18_arrivals :
    iter 229 1245158076178 = 1 ∧ iter 237 11206422685601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1245158076178 ↔ P 11206422685601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 236, value 2. -/
theorem cell18_meet : iter 236 1245158076178 = iter 236 11206422685601 := by
  decide +kernel
/-- Cell 28 at j = 4123: u = 409824419 + 4123*452984832 = 1868066286755, B = 1076006181170962, arrivals 207/261. -/
theorem cell28_arrivals :
    iter 207 1076006181170962 = 1 ∧ iter 261 9684055630538657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076006181170962 ↔ P 9684055630538657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 1076006181170962 = iter 260 9684055630538657 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 4123: [4, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 76006162 ≠ iter k 684055457 ∧
    iter k 19458977554 ≠ iter k 175130797985 :=
  ⟨cell4_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ4123

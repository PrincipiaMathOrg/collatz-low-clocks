set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1212.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1212, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1212 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1212.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1212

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










/-- Cell 0 at j = 1212: u = 0 + 1212*2 = 2424, B = 1396306, arrivals 111/168. -/
theorem cell0_arrivals :
    iter 111 1396306 = 1 ∧ iter 168 12566753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1396306 ↔ P 12566753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1396306 ≠ iter k 12566753 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1212: u = 1 + 1212*4 = 4849, B = 2793106, arrivals 93/112. -/
theorem cell1_arrivals :
    iter 93 2793106 = 1 ∧ iter 112 25137953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2793106 ↔ P 25137953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2793106 ≠ iter k 25137953 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1212: u = 7 + 1212*8 = 9703, B = 5589010, arrivals 132/59. -/
theorem cell2_arrivals :
    iter 132 5589010 = 1 ∧ iter 59 50301089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5589010 ↔ P 50301089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5589010 ≠ iter k 50301089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1212: u = 11 + 1212*16 = 19403, B = 11176210, arrivals 95/236. -/
theorem cell3_arrivals :
    iter 95 11176210 = 1 ∧ iter 236 100585889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11176210 ↔ P 100585889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11176210 ≠ iter k 100585889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1212: u = 19 + 1212*32 = 38803, B = 22350610, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 22350610 = 1 ∧ iter 134 201155489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22350610 ↔ P 201155489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 398243. -/
theorem cell4_meet : iter 28 22350610 = iter 28 201155489 := by
  decide +kernel
/-- Cell 5 at j = 1212: u = 3 + 1212*64 = 77571, B = 44680978, arrivals 124/97. -/
theorem cell5_arrivals :
    iter 124 44680978 = 1 ∧ iter 97 402128801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44680978 ↔ P 402128801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 44680978 ≠ iter k 402128801 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1212: u = 99 + 1212*128 = 155235, B = 89415442, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 89415442 = 1 ∧ iter 98 804738977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89415442 ↔ P 804738977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 3776474. -/
theorem cell6_meet : iter 22 89415442 = iter 22 804738977 := by
  decide +kernel
/-- Cell 7 at j = 1212: u = 35 + 1212*256 = 310307, B = 178736914, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 178736914 = 1 ∧ iter 118 1608632225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178736914 ↔ P 1608632225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17893874. -/
theorem cell7_meet : iter 16 178736914 = iter 16 1608632225 := by
  decide +kernel
/-- Cell 8 at j = 1212: u = 419 + 1212*512 = 620963, B = 357674770, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 357674770 = 1 ∧ iter 100 3219072929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357674770 ↔ P 3219072929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 5664917. -/
theorem cell8_meet : iter 25 357674770 = iter 25 3219072929 := by
  decide +kernel
/-- Cell 9 at j = 1212: u = 675 + 1212*1024 = 1241763, B = 715255570, arrivals 139/101. -/
theorem cell9_arrivals :
    iter 139 715255570 = 1 ∧ iter 101 6437300129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715255570 ↔ P 6437300129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 715255570 = iter 138 6437300129 := by
  decide +kernel
/-- Cell 10 at j = 1212: u = 163 + 1212*2048 = 2482339, B = 1429827346, arrivals 121/197. -/
theorem cell10_arrivals :
    iter 121 1429827346 = 1 ∧ iter 197 12868446113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1429827346 ↔ P 12868446113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 1429827346 = iter 196 12868446113 := by
  decide +kernel
/-- Cell 11 at j = 1212: u = 1187 + 1212*4096 = 4965539, B = 2860150546, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 2860150546 = 1 ∧ iter 122 25741354913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2860150546 ↔ P 25741354913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 62, value 1577. -/
theorem cell11_meet : iter 62 2860150546 = iter 62 25741354913 := by
  decide +kernel
/-- Cell 12 at j = 1212: u = 7331 + 1212*8192 = 9936035, B = 5723156242, arrivals 69/161. -/
theorem cell12_arrivals :
    iter 69 5723156242 = 1 ∧ iter 161 51508406177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5723156242 ↔ P 51508406177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 5723156242 = iter 160 51508406177 := by
  decide +kernel
/-- Cell 13 at j = 1212: u = 3235 + 1212*16384 = 19860643, B = 11439730450, arrivals 208/108. -/
theorem cell13_arrivals :
    iter 208 11439730450 = 1 ∧ iter 108 102957574049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11439730450 ↔ P 102957574049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 11439730450 = iter 207 102957574049 := by
  decide +kernel
/-- Cell 14 at j = 1212: u = 11427 + 1212*32768 = 39726243, B = 22882316050, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 22882316050 = 1 ∧ iter 144 205940844449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22882316050 ↔ P 205940844449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 101928980. -/
theorem cell14_meet : iter 30 22882316050 = iter 30 205940844449 := by
  decide +kernel
/-- Cell 16 at j = 1212: u = 27811 + 1212*131072 = 158887075, B = 91518955282, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 91518955282 = 1 ∧ iter 135 823670597537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91518955282 ↔ P 823670597537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 203834999. -/
theorem cell16_meet : iter 31 91518955282 = iter 31 823670597537 := by
  decide +kernel
/-- Cell 17 at j = 1212: u = 224419 + 1212*262144 = 317942947, B = 183135137554, arrivals 166/193. -/
theorem cell17_arrivals :
    iter 166 183135137554 = 1 ∧ iter 193 1648216237985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183135137554 ↔ P 1648216237985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 183135137554 ≠ iter k 1648216237985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1212: u = 93347 + 1212*524288 = 635530403, B = 366065512210, arrivals 113/186. -/
theorem cell18_arrivals :
    iter 113 366065512210 = 1 ∧ iter 186 3294589609889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366065512210 ↔ P 3294589609889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 366065512210 ≠ iter k 3294589609889 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1212: u = 409824419 + 1212*452984832 = 549427440803, B = 316470205902610, arrivals 172/340. -/
theorem cell28_arrivals :
    iter 172 316470205902610 = 1 ∧ iter 340 2848231853123489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316470205902610 ↔ P 2848231853123489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 339, value 2. -/
theorem cell28_meet : iter 339 316470205902610 = iter 339 2848231853123489 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1212: [0, 1, 2, 3, 5, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1396306 ≠ iter k 12566753 ∧
    iter k 2793106 ≠ iter k 25137953 ∧
    iter k 5589010 ≠ iter k 50301089 ∧
    iter k 11176210 ≠ iter k 100585889 ∧
    iter k 44680978 ≠ iter k 402128801 ∧
    iter k 183135137554 ≠ iter k 1648216237985 ∧
    iter k 366065512210 ≠ iter k 3294589609889 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1212

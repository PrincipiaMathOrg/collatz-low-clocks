set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2374.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2374, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2374 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2374.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2374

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










/-- Cell 0 at j = 2374: u = 0 + 2374*2 = 4748, B = 2734930, arrivals 112/131. -/
theorem cell0_arrivals :
    iter 112 2734930 = 1 ∧ iter 131 24614369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2734930 ↔ P 24614369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2734930 ≠ iter k 24614369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2374: u = 1 + 2374*4 = 9497, B = 5470354, arrivals 113/75. -/
theorem cell1_arrivals :
    iter 113 5470354 = 1 ∧ iter 75 49233185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5470354 ↔ P 49233185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 5470354 = iter 112 49233185 := by
  decide +kernel
/-- Cell 2 at j = 2374: u = 7 + 2374*8 = 18999, B = 10943506, arrivals 125/152. -/
theorem cell2_arrivals :
    iter 125 10943506 = 1 ∧ iter 152 98491553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10943506 ↔ P 98491553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10943506 ≠ iter k 98491553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2374: u = 11 + 2374*16 = 37995, B = 21885202, arrivals 88/88. -/
theorem cell3_arrivals :
    iter 88 21885202 = 1 ∧ iter 88 196966817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21885202 ↔ P 196966817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 1169849. -/
theorem cell3_meet : iter 28 21885202 = iter 28 196966817 := by
  decide +kernel
/-- Cell 4 at j = 2374: u = 19 + 2374*32 = 75987, B = 43768594, arrivals 78/116. -/
theorem cell4_arrivals :
    iter 78 43768594 = 1 ∧ iter 116 393917345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43768594 ↔ P 393917345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 43768594 = iter 115 393917345 := by
  decide +kernel
/-- Cell 5 at j = 2374: u = 3 + 2374*64 = 151939, B = 87516946, arrivals 193/117. -/
theorem cell5_arrivals :
    iter 193 87516946 = 1 ∧ iter 117 787652513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87516946 ↔ P 787652513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 87516946 = iter 192 787652513 := by
  decide +kernel
/-- Cell 6 at j = 2374: u = 99 + 2374*128 = 303971, B = 175087378, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 175087378 = 1 ∧ iter 148 1575786401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175087378 ↔ P 1575786401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 63, value 11726. -/
theorem cell6_meet : iter 63 175087378 = iter 63 1575786401 := by
  decide +kernel
/-- Cell 7 at j = 2374: u = 35 + 2374*256 = 607779, B = 350080786, arrivals 65/81. -/
theorem cell7_arrivals :
    iter 65 350080786 = 1 ∧ iter 81 3150727073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350080786 ↔ P 3150727073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 80, value 2. -/
theorem cell7_meet : iter 80 350080786 = iter 80 3150727073 := by
  decide +kernel
/-- Cell 8 at j = 2374: u = 419 + 2374*512 = 1215907, B = 700362514, arrivals 131/150. -/
theorem cell8_arrivals :
    iter 131 700362514 = 1 ∧ iter 150 6303262625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700362514 ↔ P 6303262625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 700362514 ≠ iter k 6303262625 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2374: u = 675 + 2374*1024 = 2431651, B = 1400631058, arrivals 94/251. -/
theorem cell9_arrivals :
    iter 94 1400631058 = 1 ∧ iter 251 12605679521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1400631058 ↔ P 12605679521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1400631058 ≠ iter k 12605679521 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2374: u = 163 + 2374*2048 = 4862115, B = 2800578322, arrivals 152/198. -/
theorem cell10_arrivals :
    iter 152 2800578322 = 1 ∧ iter 198 25205204897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2800578322 ↔ P 25205204897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 2800578322 = iter 197 25205204897 := by
  decide +kernel
/-- Cell 11 at j = 2374: u = 1187 + 2374*4096 = 9725091, B = 5601652498, arrivals 221/137. -/
theorem cell11_arrivals :
    iter 221 5601652498 = 1 ∧ iter 137 50414872481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5601652498 ↔ P 50414872481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 220, value 2. -/
theorem cell11_meet : iter 220 5601652498 = iter 220 50414872481 := by
  decide +kernel
/-- Cell 12 at j = 2374: u = 7331 + 2374*8192 = 19455139, B = 11206160146, arrivals 124/162. -/
theorem cell12_arrivals :
    iter 124 11206160146 = 1 ∧ iter 162 100855441313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11206160146 ↔ P 100855441313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 11206160146 = iter 161 100855441313 := by
  decide +kernel
/-- Cell 13 at j = 2374: u = 3235 + 2374*16384 = 38898851, B = 22405738258, arrivals 125/125. -/
theorem cell13_arrivals :
    iter 125 22405738258 = 1 ∧ iter 125 201651644321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22405738258 ↔ P 201651644321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 95060. -/
theorem cell13_meet : iter 86 22405738258 = iter 86 201651644321 := by
  decide +kernel
/-- Cell 14 at j = 2374: u = 11427 + 2374*32768 = 77802659, B = 44814331666, arrivals 267/156. -/
theorem cell14_arrivals :
    iter 267 44814331666 = 1 ∧ iter 156 403328984993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44814331666 ↔ P 403328984993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44814331666 ≠ iter k 403328984993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2374: u = 27811 + 2374*131072 = 311192739, B = 179247017746, arrivals 158/128. -/
theorem cell16_arrivals :
    iter 158 179247017746 = 1 ∧ iter 128 1613223159713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179247017746 ↔ P 1613223159713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 157, value 2. -/
theorem cell16_meet : iter 157 179247017746 = iter 157 1613223159713 := by
  decide +kernel
/-- Cell 17 at j = 2374: u = 224419 + 2374*262144 = 622554275, B = 358591262482, arrivals 110/167. -/
theorem cell17_arrivals :
    iter 110 358591262482 = 1 ∧ iter 167 3227321362337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358591262482 ↔ P 3227321362337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 358591262482 ≠ iter k 3227321362337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2374: u = 93347 + 2374*524288 = 1244753059, B = 716977762066, arrivals 160/160. -/
theorem cell18_arrivals :
    iter 160 716977762066 = 1 ∧ iter 160 6452799858593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716977762066 ↔ P 6452799858593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 68, value 1500464. -/
theorem cell18_meet : iter 68 716977762066 = iter 68 6452799858593 := by
  decide +kernel
/-- Cell 28 at j = 2374: u = 409824419 + 2374*452984832 = 1075795815587, B = 619658389778194, arrivals 138/265. -/
theorem cell28_arrivals :
    iter 138 619658389778194 = 1 ∧ iter 265 5576925508003745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619658389778194 ↔ P 5576925508003745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 619658389778194 ≠ iter k 5576925508003745 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2374: [0, 2, 8, 9, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2734930 ≠ iter k 24614369 ∧
    iter k 10943506 ≠ iter k 98491553 ∧
    iter k 700362514 ≠ iter k 6303262625 ∧
    iter k 1400631058 ≠ iter k 12605679521 ∧
    iter k 44814331666 ≠ iter k 403328984993 ∧
    iter k 358591262482 ≠ iter k 3227321362337 ∧
    iter k 619658389778194 ≠ iter k 5576925508003745 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2374

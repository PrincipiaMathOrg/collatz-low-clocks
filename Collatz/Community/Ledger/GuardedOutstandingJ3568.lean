set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3568.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3568, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3568 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3568.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3568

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










/-- Cell 0 at j = 3568: u = 0 + 3568*2 = 7136, B = 4110418, arrivals 76/76. -/
theorem cell0_arrivals :
    iter 76 4110418 = 1 ∧ iter 76 36993761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4110418 ↔ P 36993761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 17381. -/
theorem cell0_meet : iter 38 4110418 = iter 38 36993761 := by
  decide +kernel
/-- Cell 1 at j = 3568: u = 1 + 3568*4 = 14273, B = 8221330, arrivals 131/93. -/
theorem cell1_arrivals :
    iter 131 8221330 = 1 ∧ iter 93 73991969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8221330 ↔ P 73991969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8221330 = iter 130 73991969 := by
  decide +kernel
/-- Cell 2 at j = 3568: u = 7 + 3568*8 = 28551, B = 16445458, arrivals 78/127. -/
theorem cell2_arrivals :
    iter 78 16445458 = 1 ∧ iter 127 148009121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16445458 ↔ P 148009121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16445458 ≠ iter k 148009121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3568: u = 11 + 3568*16 = 57099, B = 32889106, arrivals 79/144. -/
theorem cell3_arrivals :
    iter 79 32889106 = 1 ∧ iter 144 296001953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32889106 ↔ P 296001953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32889106 ≠ iter k 296001953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3568: u = 19 + 3568*32 = 114195, B = 65776402, arrivals 80/218. -/
theorem cell4_arrivals :
    iter 80 65776402 = 1 ∧ iter 218 591987617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65776402 ↔ P 591987617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 217, value 2. -/
theorem cell4_meet : iter 217 65776402 = iter 217 591987617 := by
  decide +kernel
/-- Cell 5 at j = 3568: u = 3 + 3568*64 = 228355, B = 131532562, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 131532562 = 1 ∧ iter 135 1183793057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131532562 ↔ P 1183793057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 11110592. -/
theorem cell5_meet : iter 21 131532562 = iter 21 1183793057 := by
  decide +kernel
/-- Cell 6 at j = 3568: u = 99 + 3568*128 = 456803, B = 263118610, arrivals 136/174. -/
theorem cell6_arrivals :
    iter 136 263118610 = 1 ∧ iter 174 2368067489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263118610 ↔ P 2368067489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 263118610 = iter 173 2368067489 := by
  decide +kernel
/-- Cell 7 at j = 3568: u = 35 + 3568*256 = 913443, B = 526143250, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 526143250 = 1 ∧ iter 164 4735289249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526143250 ↔ P 4735289249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52673735. -/
theorem cell7_meet : iter 16 526143250 = iter 16 4735289249 := by
  decide +kernel
/-- Cell 8 at j = 3568: u = 419 + 3568*512 = 1827235, B = 1052487442, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1052487442 = 1 ∧ iter 100 9472386977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052487442 ↔ P 9472386977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 79025690. -/
theorem cell8_meet : iter 18 1052487442 = iter 18 9472386977 := by
  decide +kernel
/-- Cell 9 at j = 3568: u = 675 + 3568*1024 = 3654307, B = 2104880914, arrivals 134/101. -/
theorem cell9_arrivals :
    iter 134 2104880914 = 1 ∧ iter 101 18943928225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2104880914 ↔ P 18943928225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2104880914 ≠ iter k 18943928225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3568: u = 163 + 3568*2048 = 7307427, B = 4209078034, arrivals 102/205. -/
theorem cell10_arrivals :
    iter 102 4209078034 = 1 ∧ iter 205 37881702305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4209078034 ↔ P 37881702305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4209078034 ≠ iter k 37881702305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3568: u = 1187 + 3568*4096 = 14615715, B = 8418651922, arrivals 103/168. -/
theorem cell11_arrivals :
    iter 103 8418651922 = 1 ∧ iter 168 75767867297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8418651922 ↔ P 75767867297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8418651922 ≠ iter k 75767867297 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3568: u = 7331 + 3568*8192 = 29236387, B = 16840158994, arrivals 237/180. -/
theorem cell12_arrivals :
    iter 237 16840158994 = 1 ∧ iter 180 151561430945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16840158994 ↔ P 151561430945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16840158994 ≠ iter k 151561430945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3568: u = 3235 + 3568*16384 = 58461347, B = 33673735954, arrivals 154/208. -/
theorem cell13_arrivals :
    iter 154 33673735954 = 1 ∧ iter 208 303063623585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33673735954 ↔ P 303063623585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 33673735954 = iter 207 303063623585 := by
  decide +kernel
/-- Cell 14 at j = 3568: u = 11427 + 3568*32768 = 116927651, B = 67350327058, arrivals 136/266. -/
theorem cell14_arrivals :
    iter 136 67350327058 = 1 ∧ iter 266 606152943521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67350327058 ↔ P 606152943521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 265, value 2. -/
theorem cell14_meet : iter 265 67350327058 = iter 265 606152943521 := by
  decide +kernel
/-- Cell 16 at j = 3568: u = 27811 + 3568*131072 = 467692707, B = 269390999314, arrivals 157/268. -/
theorem cell16_arrivals :
    iter 157 269390999314 = 1 ∧ iter 268 2424518993825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269390999314 ↔ P 2424518993825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 269390999314 ≠ iter k 2424518993825 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3568: u = 224419 + 3568*262144 = 935554211, B = 538879225618, arrivals 185/177. -/
theorem cell17_arrivals :
    iter 185 538879225618 = 1 ∧ iter 177 4849913030561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538879225618 ↔ P 4849913030561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 538879225618 = iter 184 4849913030561 := by
  decide +kernel
/-- Cell 18 at j = 3568: u = 93347 + 3568*524288 = 1870752931, B = 1077553688338, arrivals 129/175. -/
theorem cell18_arrivals :
    iter 129 1077553688338 = 1 ∧ iter 175 9697983195041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077553688338 ↔ P 9697983195041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1077553688338 = iter 174 9697983195041 := by
  decide +kernel
/-- Cell 28 at j = 3568: u = 409824419 + 3568*452984832 = 1616659704995, B = 931195990077202, arrivals 248/191. -/
theorem cell28_arrivals :
    iter 248 931195990077202 = 1 ∧ iter 191 8380763910694817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931195990077202 ↔ P 8380763910694817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 931195990077202 ≠ iter k 8380763910694817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3568: [2, 3, 9, 10, 11, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16445458 ≠ iter k 148009121 ∧
    iter k 32889106 ≠ iter k 296001953 ∧
    iter k 2104880914 ≠ iter k 18943928225 ∧
    iter k 4209078034 ≠ iter k 37881702305 ∧
    iter k 8418651922 ≠ iter k 75767867297 ∧
    iter k 16840158994 ≠ iter k 151561430945 ∧
    iter k 269390999314 ≠ iter k 2424518993825 ∧
    iter k 931195990077202 ≠ iter k 8380763910694817 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3568

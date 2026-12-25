set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1254.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1254, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1254 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1254.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1254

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










/-- Cell 0 at j = 1254: u = 0 + 1254*2 = 2508, B = 1444690, arrivals 81/176. -/
theorem cell0_arrivals :
    iter 81 1444690 = 1 ∧ iter 176 13002209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1444690 ↔ P 13002209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1444690 ≠ iter k 13002209 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1254: u = 1 + 1254*4 = 5017, B = 2889874, arrivals 66/66. -/
theorem cell1_arrivals :
    iter 66 2889874 = 1 ∧ iter 66 26008865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2889874 ↔ P 26008865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 7733. -/
theorem cell1_meet : iter 45 2889874 = iter 45 26008865 := by
  decide +kernel
/-- Cell 2 at j = 1254: u = 7 + 1254*8 = 10039, B = 5782546, arrivals 67/148. -/
theorem cell2_arrivals :
    iter 67 5782546 = 1 ∧ iter 148 52042913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5782546 ↔ P 52042913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5782546 ≠ iter k 52042913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1254: u = 11 + 1254*16 = 20075, B = 11563282, arrivals 103/160. -/
theorem cell3_arrivals :
    iter 103 11563282 = 1 ∧ iter 160 104069537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11563282 ↔ P 104069537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11563282 ≠ iter k 104069537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1254: u = 19 + 1254*32 = 40147, B = 23124754, arrivals 245/104. -/
theorem cell4_arrivals :
    iter 245 23124754 = 1 ∧ iter 104 208122785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23124754 ↔ P 208122785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23124754 ≠ iter k 208122785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1254: u = 3 + 1254*64 = 80259, B = 46229266, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 46229266 = 1 ∧ iter 143 416063393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46229266 ↔ P 416063393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 2603333. -/
theorem cell5_meet : iter 20 46229266 = iter 20 416063393 := by
  decide +kernel
/-- Cell 6 at j = 1254: u = 99 + 1254*128 = 160611, B = 92512018, arrivals 182/182. -/
theorem cell6_arrivals :
    iter 182 92512018 = 1 ∧ iter 182 832608161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92512018 ↔ P 832608161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 107, value 299. -/
theorem cell6_meet : iter 107 92512018 = iter 107 832608161 := by
  decide +kernel
/-- Cell 7 at j = 1254: u = 35 + 1254*256 = 321059, B = 184930066, arrivals 145/45. -/
theorem cell7_arrivals :
    iter 145 184930066 = 1 ∧ iter 45 1664370593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184930066 ↔ P 1664370593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 144, value 2. -/
theorem cell7_meet : iter 144 184930066 = iter 144 1664370593 := by
  decide +kernel
/-- Cell 8 at j = 1254: u = 419 + 1254*512 = 642467, B = 370061074, arrivals 146/111. -/
theorem cell8_arrivals :
    iter 146 370061074 = 1 ∧ iter 111 3330549665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370061074 ↔ P 3330549665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 370061074 ≠ iter k 3330549665 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1254: u = 675 + 1254*1024 = 1284771, B = 740028178, arrivals 296/185. -/
theorem cell9_arrivals :
    iter 296 740028178 = 1 ∧ iter 185 6660253601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740028178 ↔ P 6660253601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 740028178 ≠ iter k 6660253601 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1254: u = 163 + 1254*2048 = 2568355, B = 1479372562, arrivals 113/129. -/
theorem cell10_arrivals :
    iter 113 1479372562 = 1 ∧ iter 129 13314353057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1479372562 ↔ P 13314353057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 1479372562 = iter 128 13314353057 := by
  decide +kernel
/-- Cell 11 at j = 1254: u = 1187 + 1254*4096 = 5137571, B = 2959240978, arrivals 76/176. -/
theorem cell11_arrivals :
    iter 76 2959240978 = 1 ∧ iter 176 26633168801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2959240978 ↔ P 26633168801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 2959240978 = iter 175 26633168801 := by
  decide +kernel
/-- Cell 12 at j = 1254: u = 7331 + 1254*8192 = 10280099, B = 5921337106, arrivals 188/196. -/
theorem cell12_arrivals :
    iter 188 5921337106 = 1 ∧ iter 196 53292033953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5921337106 ↔ P 53292033953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 5921337106 = iter 195 53292033953 := by
  decide +kernel
/-- Cell 13 at j = 1254: u = 3235 + 1254*16384 = 20548771, B = 11836092178, arrivals 78/170. -/
theorem cell13_arrivals :
    iter 78 11836092178 = 1 ∧ iter 170 106524829601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11836092178 ↔ P 106524829601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 11836092178 = iter 169 106524829601 := by
  decide +kernel
/-- Cell 14 at j = 1254: u = 11427 + 1254*32768 = 41102499, B = 23675039506, arrivals 133/160. -/
theorem cell14_arrivals :
    iter 133 23675039506 = 1 ∧ iter 160 213075355553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23675039506 ↔ P 213075355553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23675039506 ≠ iter k 213075355553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1254: u = 27811 + 1254*131072 = 164392099, B = 94689849106, arrivals 165/119. -/
theorem cell16_arrivals :
    iter 165 94689849106 = 1 ∧ iter 119 852208641953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94689849106 ↔ P 852208641953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 94689849106 = iter 164 852208641953 := by
  decide +kernel
/-- Cell 17 at j = 1254: u = 224419 + 1254*262144 = 328952995, B = 189476925202, arrivals 120/247. -/
theorem cell17_arrivals :
    iter 120 189476925202 = 1 ∧ iter 247 1705292326817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189476925202 ↔ P 1705292326817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 189476925202 ≠ iter k 1705292326817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1254: u = 93347 + 1254*524288 = 657550499, B = 378749087506, arrivals 167/137. -/
theorem cell18_arrivals :
    iter 167 378749087506 = 1 ∧ iter 137 3408741787553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378749087506 ↔ P 3408741787553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 378749087506 = iter 166 3408741787553 := by
  decide +kernel
/-- Cell 28 at j = 1254: u = 409824419 + 1254*452984832 = 568452803747, B = 327428814958354, arrivals 237/245. -/
theorem cell28_arrivals :
    iter 237 327428814958354 = 1 ∧ iter 245 2946859334625185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327428814958354 ↔ P 2946859334625185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 327428814958354 = iter 244 2946859334625185 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1254: [0, 2, 3, 4, 8, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1444690 ≠ iter k 13002209 ∧
    iter k 5782546 ≠ iter k 52042913 ∧
    iter k 11563282 ≠ iter k 104069537 ∧
    iter k 23124754 ≠ iter k 208122785 ∧
    iter k 370061074 ≠ iter k 3330549665 ∧
    iter k 740028178 ≠ iter k 6660253601 ∧
    iter k 23675039506 ≠ iter k 213075355553 ∧
    iter k 189476925202 ≠ iter k 1705292326817 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1254

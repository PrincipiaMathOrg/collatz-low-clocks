set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2671.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2671, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2671 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2671.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2671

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










/-- Cell 0 at j = 2671: u = 0 + 2671*2 = 5342, B = 3077074, arrivals 109/128. -/
theorem cell0_arrivals :
    iter 109 3077074 = 1 ∧ iter 128 27693665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3077074 ↔ P 27693665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3077074 ≠ iter k 27693665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2671: u = 1 + 2671*4 = 10685, B = 6154642, arrivals 56/148. -/
theorem cell1_arrivals :
    iter 56 6154642 = 1 ∧ iter 148 55391777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6154642 ↔ P 55391777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 6154642 = iter 147 55391777 := by
  decide +kernel
/-- Cell 2 at j = 2671: u = 7 + 2671*8 = 21375, B = 12312082, arrivals 76/141. -/
theorem cell2_arrivals :
    iter 76 12312082 = 1 ∧ iter 141 110808737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12312082 ↔ P 110808737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12312082 ≠ iter k 110808737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2671: u = 11 + 2671*16 = 42747, B = 24622354, arrivals 74/142. -/
theorem cell3_arrivals :
    iter 74 24622354 = 1 ∧ iter 142 221601185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24622354 ↔ P 221601185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 24622354 = iter 141 221601185 := by
  decide +kernel
/-- Cell 4 at j = 2671: u = 19 + 2671*32 = 85491, B = 49242898, arrivals 113/281. -/
theorem cell4_arrivals :
    iter 113 49242898 = 1 ∧ iter 281 443186081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49242898 ↔ P 443186081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 280, value 2. -/
theorem cell4_meet : iter 280 49242898 = iter 280 443186081 := by
  decide +kernel
/-- Cell 5 at j = 2671: u = 3 + 2671*64 = 170947, B = 98465554, arrivals 128/128. -/
theorem cell5_arrivals :
    iter 128 98465554 = 1 ∧ iter 128 886189985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98465554 ↔ P 886189985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 96, value 72272. -/
theorem cell5_meet : iter 96 98465554 = iter 96 886189985 := by
  decide +kernel
/-- Cell 6 at j = 2671: u = 99 + 2671*128 = 341987, B = 196984594, arrivals 80/80. -/
theorem cell6_arrivals :
    iter 80 196984594 = 1 ∧ iter 80 1772861345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196984594 ↔ P 1772861345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 9994880. -/
theorem cell6_meet : iter 36 196984594 = iter 36 1772861345 := by
  decide +kernel
/-- Cell 7 at j = 2671: u = 35 + 2671*256 = 683811, B = 393875218, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 393875218 = 1 ∧ iter 154 3544876961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393875218 ↔ P 3544876961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 88721993. -/
theorem cell7_meet : iter 18 393875218 = iter 18 3544876961 := by
  decide +kernel
/-- Cell 8 at j = 2671: u = 419 + 2671*512 = 1367971, B = 787951378, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 787951378 = 1 ∧ iter 128 7091562401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787951378 ↔ P 7091562401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 47, value 1581248. -/
theorem cell8_meet : iter 47 787951378 = iter 47 7091562401 := by
  decide +kernel
/-- Cell 9 at j = 2671: u = 675 + 2671*1024 = 2735779, B = 1575808786, arrivals 148/148. -/
theorem cell9_arrivals :
    iter 148 1575808786 = 1 ∧ iter 148 14182279073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1575808786 ↔ P 14182279073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 64, value 1424648. -/
theorem cell9_meet : iter 64 1575808786 = iter 64 14182279073 := by
  decide +kernel
/-- Cell 10 at j = 2671: u = 163 + 2671*2048 = 5470371, B = 3150933778, arrivals 138/260. -/
theorem cell10_arrivals :
    iter 138 3150933778 = 1 ∧ iter 260 28358404001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3150933778 ↔ P 28358404001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 259, value 2. -/
theorem cell10_meet : iter 259 3150933778 = iter 259 28358404001 := by
  decide +kernel
/-- Cell 11 at j = 2671: u = 1187 + 2671*4096 = 10941603, B = 6302363410, arrivals 169/120. -/
theorem cell11_arrivals :
    iter 169 6302363410 = 1 ∧ iter 120 56721270689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6302363410 ↔ P 56721270689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6302363410 ≠ iter k 56721270689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2671: u = 7331 + 2671*8192 = 21888163, B = 12607581970, arrivals 132/159. -/
theorem cell12_arrivals :
    iter 132 12607581970 = 1 ∧ iter 159 113468237729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12607581970 ↔ P 113468237729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12607581970 ≠ iter k 113468237729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2671: u = 3235 + 2671*16384 = 43764899, B = 25208581906, arrivals 122/122. -/
theorem cell13_arrivals :
    iter 122 25208581906 = 1 ∧ iter 122 226877237153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25208581906 ↔ P 226877237153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 75, value 100154. -/
theorem cell13_meet : iter 75 25208581906 = iter 75 226877237153 := by
  decide +kernel
/-- Cell 14 at j = 2671: u = 11427 + 2671*32768 = 87534755, B = 50420018962, arrivals 161/161. -/
theorem cell14_arrivals :
    iter 161 50420018962 = 1 ∧ iter 161 453780170657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50420018962 ↔ P 453780170657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 103, value 96371. -/
theorem cell14_meet : iter 103 50420018962 = iter 103 453780170657 := by
  decide +kernel
/-- Cell 16 at j = 2671: u = 27811 + 2671*131072 = 350121123, B = 201669766930, arrivals 125/155. -/
theorem cell16_arrivals :
    iter 125 201669766930 = 1 ∧ iter 155 1815027902369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201669766930 ↔ P 1815027902369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 201669766930 = iter 154 1815027902369 := by
  decide +kernel
/-- Cell 17 at j = 2671: u = 224419 + 2671*262144 = 700411043, B = 403436760850, arrivals 172/91. -/
theorem cell17_arrivals :
    iter 172 403436760850 = 1 ∧ iter 91 3630930847649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403436760850 ↔ P 3630930847649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 403436760850 ≠ iter k 3630930847649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2671: u = 93347 + 2671*524288 = 1400466595, B = 806668758802, arrivals 157/157. -/
theorem cell18_arrivals :
    iter 157 806668758802 = 1 ∧ iter 157 7260018829217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806668758802 ↔ P 7260018829217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 76, value 178049. -/
theorem cell18_meet : iter 76 806668758802 = iter 76 7260018829217 := by
  decide +kernel
/-- Cell 28 at j = 2671: u = 409824419 + 2671*452984832 = 1210332310691, B = 697151410958098, arrivals 246/200. -/
theorem cell28_arrivals :
    iter 246 697151410958098 = 1 ∧ iter 200 6274362698622881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697151410958098 ↔ P 6274362698622881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 245, value 2. -/
theorem cell28_meet : iter 245 697151410958098 = iter 245 6274362698622881 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2671: [0, 2, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3077074 ≠ iter k 27693665 ∧
    iter k 12312082 ≠ iter k 110808737 ∧
    iter k 6302363410 ≠ iter k 56721270689 ∧
    iter k 12607581970 ≠ iter k 113468237729 ∧
    iter k 403436760850 ≠ iter k 3630930847649 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2671

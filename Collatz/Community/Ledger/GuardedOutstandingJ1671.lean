set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1671.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1671, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1671 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1671.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1671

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










/-- Cell 0 at j = 1671: u = 0 + 1671*2 = 3342, B = 1925074, arrivals 105/105. -/
theorem cell0_arrivals :
    iter 105 1925074 = 1 ∧ iter 105 17325665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1925074 ↔ P 17325665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 390710. -/
theorem cell0_meet : iter 34 1925074 = iter 34 17325665 := by
  decide +kernel
/-- Cell 1 at j = 1671: u = 1 + 1671*4 = 6685, B = 3850642, arrivals 68/152. -/
theorem cell1_arrivals :
    iter 68 3850642 = 1 ∧ iter 152 34655777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3850642 ↔ P 34655777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 151, value 2. -/
theorem cell1_meet : iter 151 3850642 = iter 151 34655777 := by
  decide +kernel
/-- Cell 2 at j = 1671: u = 7 + 1671*8 = 13375, B = 7704082, arrivals 180/69. -/
theorem cell2_arrivals :
    iter 180 7704082 = 1 ∧ iter 69 69336737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7704082 ↔ P 69336737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7704082 ≠ iter k 69336737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1671: u = 11 + 1671*16 = 26747, B = 15406354, arrivals 143/235. -/
theorem cell3_arrivals :
    iter 143 15406354 = 1 ∧ iter 235 138657185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15406354 ↔ P 138657185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 234, value 2. -/
theorem cell3_meet : iter 234 15406354 = iter 234 138657185 := by
  decide +kernel
/-- Cell 4 at j = 1671: u = 19 + 1671*32 = 53491, B = 30810898, arrivals 144/109. -/
theorem cell4_arrivals :
    iter 144 30810898 = 1 ∧ iter 109 277298081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30810898 ↔ P 277298081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30810898 ≠ iter k 277298081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1671: u = 3 + 1671*64 = 106947, B = 61601554, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 61601554 = 1 ∧ iter 140 554413985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61601554 ↔ P 554413985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 88, value 142895. -/
theorem cell5_meet : iter 88 61601554 = iter 88 554413985 := by
  decide +kernel
/-- Cell 6 at j = 1671: u = 99 + 1671*128 = 213987, B = 123256594, arrivals 173/173. -/
theorem cell6_arrivals :
    iter 173 123256594 = 1 ∧ iter 173 1109309345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123256594 ↔ P 1109309345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 100063451. -/
theorem cell6_meet : iter 32 123256594 = iter 32 1109309345 := by
  decide +kernel
/-- Cell 7 at j = 1671: u = 35 + 1671*256 = 427811, B = 246419218, arrivals 109/112. -/
theorem cell7_arrivals :
    iter 109 246419218 = 1 ∧ iter 112 2217772961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246419218 ↔ P 2217772961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 246419218 ≠ iter k 2217772961 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1671: u = 419 + 1671*512 = 855971, B = 493039378, arrivals 148/186. -/
theorem cell8_arrivals :
    iter 148 493039378 = 1 ∧ iter 186 4437354401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493039378 ↔ P 4437354401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 185, value 2. -/
theorem cell8_meet : iter 185 493039378 = iter 185 4437354401 := by
  decide +kernel
/-- Cell 9 at j = 1671: u = 675 + 1671*1024 = 1711779, B = 985984786, arrivals 114/114. -/
theorem cell9_arrivals :
    iter 114 985984786 = 1 ∧ iter 114 8873863073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985984786 ↔ P 8873863073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 694838. -/
theorem cell9_meet : iter 39 985984786 = iter 39 8873863073 := by
  decide +kernel
/-- Cell 10 at j = 1671: u = 163 + 1671*2048 = 3422371, B = 1971285778, arrivals 96/188. -/
theorem cell10_arrivals :
    iter 96 1971285778 = 1 ∧ iter 188 17741572001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1971285778 ↔ P 17741572001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 187, value 2. -/
theorem cell10_meet : iter 187 1971285778 = iter 187 17741572001 := by
  decide +kernel
/-- Cell 11 at j = 1671: u = 1187 + 1671*4096 = 6845603, B = 3943067410, arrivals 146/189. -/
theorem cell11_arrivals :
    iter 146 3943067410 = 1 ∧ iter 189 35487606689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3943067410 ↔ P 35487606689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3943067410 ≠ iter k 35487606689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1671: u = 7331 + 1671*8192 = 13696163, B = 7888989970, arrivals 152/244. -/
theorem cell12_arrivals :
    iter 152 7888989970 = 1 ∧ iter 244 71000909729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7888989970 ↔ P 71000909729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 243, value 2. -/
theorem cell12_meet : iter 243 7888989970 = iter 243 71000909729 := by
  decide +kernel
/-- Cell 13 at j = 1671: u = 3235 + 1671*16384 = 27380899, B = 15771397906, arrivals 148/118. -/
theorem cell13_arrivals :
    iter 148 15771397906 = 1 ∧ iter 118 141942581153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15771397906 ↔ P 141942581153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 147, value 2. -/
theorem cell13_meet : iter 147 15771397906 = iter 147 141942581153 := by
  decide +kernel
/-- Cell 14 at j = 1671: u = 11427 + 1671*32768 = 54766755, B = 31545650962, arrivals 149/149. -/
theorem cell14_arrivals :
    iter 149 31545650962 = 1 ∧ iter 149 283910858657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31545650962 ↔ P 283910858657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 109, value 2060372. -/
theorem cell14_meet : iter 109 31545650962 = iter 109 283910858657 := by
  decide +kernel
/-- Cell 16 at j = 1671: u = 27811 + 1671*131072 = 219049123, B = 126172294930, arrivals 167/167. -/
theorem cell16_arrivals :
    iter 167 126172294930 = 1 ∧ iter 167 1135550654369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126172294930 ↔ P 1135550654369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 281016425. -/
theorem cell16_meet : iter 31 126172294930 = iter 31 1135550654369 := by
  decide +kernel
/-- Cell 17 at j = 1671: u = 224419 + 1671*262144 = 438267043, B = 252441816850, arrivals 184/184. -/
theorem cell17_arrivals :
    iter 184 252441816850 = 1 ∧ iter 184 2271976351649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252441816850 ↔ P 2271976351649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 121, value 1343. -/
theorem cell17_meet : iter 121 252441816850 = iter 121 2271976351649 := by
  decide +kernel
/-- Cell 18 at j = 1671: u = 93347 + 1671*524288 = 876178595, B = 504678870802, arrivals 196/261. -/
theorem cell18_arrivals :
    iter 196 504678870802 = 1 ∧ iter 261 4542109837217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504678870802 ↔ P 4542109837217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 504678870802 ≠ iter k 4542109837217 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1671: u = 409824419 + 1671*452984832 = 757347478691, B = 436232147726098, arrivals 182/239. -/
theorem cell28_arrivals :
    iter 182 436232147726098 = 1 ∧ iter 239 3926089329534881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436232147726098 ↔ P 3926089329534881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 436232147726098 ≠ iter k 3926089329534881 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1671: [2, 4, 7, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7704082 ≠ iter k 69336737 ∧
    iter k 30810898 ≠ iter k 277298081 ∧
    iter k 246419218 ≠ iter k 2217772961 ∧
    iter k 3943067410 ≠ iter k 35487606689 ∧
    iter k 504678870802 ≠ iter k 4542109837217 ∧
    iter k 436232147726098 ≠ iter k 3926089329534881 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1671

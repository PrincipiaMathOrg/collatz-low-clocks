set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2949.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2949, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2949 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2949.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2949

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










/-- Cell 0 at j = 2949: u = 0 + 2949*2 = 5898, B = 3397330, arrivals 117/136. -/
theorem cell0_arrivals :
    iter 117 3397330 = 1 ∧ iter 136 30575969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3397330 ↔ P 30575969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3397330 ≠ iter k 30575969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2949: u = 1 + 2949*4 = 11797, B = 6795154, arrivals 118/164. -/
theorem cell1_arrivals :
    iter 118 6795154 = 1 ∧ iter 164 61156385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6795154 ↔ P 61156385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 163, value 2. -/
theorem cell1_meet : iter 163 6795154 = iter 163 61156385 := by
  decide +kernel
/-- Cell 2 at j = 2949: u = 7 + 2949*8 = 23599, B = 13593106, arrivals 203/127. -/
theorem cell2_arrivals :
    iter 203 13593106 = 1 ∧ iter 127 122337953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13593106 ↔ P 122337953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 202, value 2. -/
theorem cell2_meet : iter 202 13593106 = iter 202 122337953 := by
  decide +kernel
/-- Cell 3 at j = 2949: u = 11 + 2949*16 = 47195, B = 27184402, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 27184402 = 1 ∧ iter 101 244659617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27184402 ↔ P 244659617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 1722206. -/
theorem cell3_meet : iter 23 27184402 = iter 23 244659617 := by
  decide +kernel
/-- Cell 4 at j = 2949: u = 19 + 2949*32 = 94387, B = 54366994, arrivals 232/102. -/
theorem cell4_arrivals :
    iter 232 54366994 = 1 ∧ iter 102 489302945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54366994 ↔ P 489302945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 231, value 2. -/
theorem cell4_meet : iter 231 54366994 = iter 231 489302945 := by
  decide +kernel
/-- Cell 5 at j = 2949: u = 3 + 2949*64 = 188739, B = 108713746, arrivals 176/176. -/
theorem cell5_arrivals :
    iter 176 108713746 = 1 ∧ iter 176 978423713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108713746 ↔ P 978423713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 102, value 302960. -/
theorem cell5_meet : iter 102 108713746 = iter 102 978423713 := by
  decide +kernel
/-- Cell 6 at j = 2949: u = 99 + 2949*128 = 377571, B = 217480978, arrivals 104/142. -/
theorem cell6_arrivals :
    iter 104 217480978 = 1 ∧ iter 142 1957328801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217480978 ↔ P 1957328801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 141, value 2. -/
theorem cell6_meet : iter 141 217480978 = iter 141 1957328801 := by
  decide +kernel
/-- Cell 7 at j = 2949: u = 35 + 2949*256 = 754979, B = 434867986, arrivals 170/143. -/
theorem cell7_arrivals :
    iter 170 434867986 = 1 ∧ iter 143 3913811873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434867986 ↔ P 3913811873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 434867986 ≠ iter k 3913811873 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2949: u = 419 + 2949*512 = 1510307, B = 869936914, arrivals 106/133. -/
theorem cell8_arrivals :
    iter 106 869936914 = 1 ∧ iter 133 7829432225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869936914 ↔ P 7829432225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 869936914 ≠ iter k 7829432225 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2949: u = 675 + 2949*1024 = 3020451, B = 1739779858, arrivals 134/248. -/
theorem cell9_arrivals :
    iter 134 1739779858 = 1 ∧ iter 248 15658018721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1739779858 ↔ P 15658018721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 247, value 2. -/
theorem cell9_meet : iter 247 1739779858 = iter 247 15658018721 := by
  decide +kernel
/-- Cell 10 at j = 2949: u = 163 + 2949*2048 = 6039715, B = 3478875922, arrivals 146/173. -/
theorem cell10_arrivals :
    iter 146 3478875922 = 1 ∧ iter 173 31309883297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3478875922 ↔ P 31309883297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3478875922 ≠ iter k 31309883297 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2949: u = 1187 + 2949*4096 = 12080291, B = 6958247698, arrivals 174/239. -/
theorem cell11_arrivals :
    iter 174 6958247698 = 1 ∧ iter 239 62624229281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6958247698 ↔ P 62624229281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6958247698 ≠ iter k 62624229281 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2949: u = 7331 + 2949*8192 = 24165539, B = 13919350546, arrivals 137/156. -/
theorem cell12_arrivals :
    iter 137 13919350546 = 1 ∧ iter 156 125274154913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13919350546 ↔ P 125274154913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13919350546 ≠ iter k 125274154913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2949: u = 3235 + 2949*16384 = 48319651, B = 27832119058, arrivals 176/157. -/
theorem cell13_arrivals :
    iter 176 27832119058 = 1 ∧ iter 157 250489071521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27832119058 ↔ P 250489071521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27832119058 ≠ iter k 250489071521 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2949: u = 11427 + 2949*32768 = 96644259, B = 55667093266, arrivals 185/150. -/
theorem cell14_arrivals :
    iter 185 55667093266 = 1 ∧ iter 150 501003839393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55667093266 ↔ P 501003839393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55667093266 ≠ iter k 501003839393 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2949: u = 27811 + 2949*131072 = 386559139, B = 222658064146, arrivals 152/198. -/
theorem cell16_arrivals :
    iter 152 222658064146 = 1 ∧ iter 198 2003922577313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222658064146 ↔ P 2003922577313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 222658064146 = iter 197 2003922577313 := by
  decide +kernel
/-- Cell 17 at j = 2949: u = 224419 + 2949*262144 = 773287075, B = 445413355282, arrivals 153/142. -/
theorem cell17_arrivals :
    iter 153 445413355282 = 1 ∧ iter 142 4008720197537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445413355282 ↔ P 4008720197537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 445413355282 ≠ iter k 4008720197537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2949: u = 93347 + 2949*524288 = 1546218659, B = 890621947666, arrivals 181/173. -/
theorem cell18_arrivals :
    iter 181 890621947666 = 1 ∧ iter 173 8015597528993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890621947666 ↔ P 8015597528993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 890621947666 = iter 180 8015597528993 := by
  decide +kernel
/-- Cell 28 at j = 2949: u = 409824419 + 2949*452984832 = 1336262093987, B = 769686966136594, arrivals 186/197. -/
theorem cell28_arrivals :
    iter 186 769686966136594 = 1 ∧ iter 197 6927182695229345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769686966136594 ↔ P 6927182695229345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 769686966136594 ≠ iter k 6927182695229345 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2949: [0, 7, 8, 10, 11, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3397330 ≠ iter k 30575969 ∧
    iter k 434867986 ≠ iter k 3913811873 ∧
    iter k 869936914 ≠ iter k 7829432225 ∧
    iter k 3478875922 ≠ iter k 31309883297 ∧
    iter k 6958247698 ≠ iter k 62624229281 ∧
    iter k 13919350546 ≠ iter k 125274154913 ∧
    iter k 27832119058 ≠ iter k 250489071521 ∧
    iter k 55667093266 ≠ iter k 501003839393 ∧
    iter k 445413355282 ≠ iter k 4008720197537 ∧
    iter k 769686966136594 ≠ iter k 6927182695229345 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2949

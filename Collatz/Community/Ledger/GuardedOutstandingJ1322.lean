set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1322.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1322, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1322 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1322.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1322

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










/-- Cell 0 at j = 1322: u = 0 + 1322*2 = 2644, B = 1523026, arrivals 73/127. -/
theorem cell0_arrivals :
    iter 73 1523026 = 1 ∧ iter 127 13707233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1523026 ↔ P 13707233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 1523026 = iter 126 13707233 := by
  decide +kernel
/-- Cell 1 at j = 1322: u = 1 + 1322*4 = 5289, B = 3046546, arrivals 147/128. -/
theorem cell1_arrivals :
    iter 147 3046546 = 1 ∧ iter 128 27418913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3046546 ↔ P 27418913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3046546 ≠ iter k 27418913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1322: u = 7 + 1322*8 = 10583, B = 6095890, arrivals 148/232. -/
theorem cell2_arrivals :
    iter 148 6095890 = 1 ∧ iter 232 54863009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6095890 ↔ P 54863009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 231, value 2. -/
theorem cell2_meet : iter 231 6095890 = iter 231 54863009 := by
  decide +kernel
/-- Cell 3 at j = 1322: u = 11 + 1322*16 = 21163, B = 12189970, arrivals 65/149. -/
theorem cell3_arrivals :
    iter 65 12189970 = 1 ∧ iter 149 109709729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12189970 ↔ P 109709729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 12189970 = iter 148 109709729 := by
  decide +kernel
/-- Cell 4 at j = 1322: u = 19 + 1322*32 = 42323, B = 24378130, arrivals 61/188. -/
theorem cell4_arrivals :
    iter 61 24378130 = 1 ∧ iter 188 219403169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24378130 ↔ P 219403169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24378130 ≠ iter k 219403169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1322: u = 3 + 1322*64 = 84611, B = 48736018, arrivals 62/62. -/
theorem cell5_arrivals :
    iter 62 48736018 = 1 ∧ iter 62 438624161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48736018 ↔ P 438624161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 162821. -/
theorem cell5_meet : iter 32 48736018 = iter 32 438624161 := by
  decide +kernel
/-- Cell 6 at j = 1322: u = 99 + 1322*128 = 169315, B = 97525522, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 97525522 = 1 ∧ iter 152 877729697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97525522 ↔ P 877729697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 8238008. -/
theorem cell6_meet : iter 21 97525522 = iter 21 877729697 := by
  decide +kernel
/-- Cell 7 at j = 1322: u = 35 + 1322*256 = 338467, B = 194957074, arrivals 199/64. -/
theorem cell7_arrivals :
    iter 199 194957074 = 1 ∧ iter 64 1754613665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194957074 ↔ P 1754613665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 194957074 ≠ iter k 1754613665 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1322: u = 419 + 1322*512 = 677283, B = 390115090, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 390115090 = 1 ∧ iter 192 3511035809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390115090 ↔ P 3511035809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 98859386. -/
theorem cell8_meet : iter 21 390115090 = iter 21 3511035809 := by
  decide +kernel
/-- Cell 9 at j = 1322: u = 675 + 1322*1024 = 1354403, B = 780136210, arrivals 163/201. -/
theorem cell9_arrivals :
    iter 163 780136210 = 1 ∧ iter 201 7021225889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780136210 ↔ P 7021225889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 780136210 = iter 200 7021225889 := by
  decide +kernel
/-- Cell 10 at j = 1322: u = 163 + 1322*2048 = 2707619, B = 1559588626, arrivals 67/156. -/
theorem cell10_arrivals :
    iter 67 1559588626 = 1 ∧ iter 156 14036297633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1559588626 ↔ P 14036297633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1559588626 ≠ iter k 14036297633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1322: u = 1187 + 1322*4096 = 5416099, B = 3119673106, arrivals 157/260. -/
theorem cell11_arrivals :
    iter 157 3119673106 = 1 ∧ iter 260 28077057953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3119673106 ↔ P 28077057953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3119673106 ≠ iter k 28077057953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1322: u = 7331 + 1322*8192 = 10837155, B = 6242201362, arrivals 166/166. -/
theorem cell12_arrivals :
    iter 166 6242201362 = 1 ∧ iter 166 56179812257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6242201362 ↔ P 56179812257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 97, value 3143. -/
theorem cell12_meet : iter 97 6242201362 = iter 97 56179812257 := by
  decide +kernel
/-- Cell 13 at j = 1322: u = 3235 + 1322*16384 = 21662883, B = 12477820690, arrivals 178/121. -/
theorem cell13_arrivals :
    iter 178 12477820690 = 1 ∧ iter 121 112300386209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12477820690 ↔ P 112300386209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12477820690 ≠ iter k 112300386209 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1322: u = 11427 + 1322*32768 = 43330723, B = 24958496530, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 24958496530 = 1 ∧ iter 187 224626468769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24958496530 ↔ P 224626468769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 1338653. -/
theorem cell14_meet : iter 76 24958496530 = iter 76 224626468769 := by
  decide +kernel
/-- Cell 16 at j = 1322: u = 27811 + 1322*131072 = 173304995, B = 99823677202, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 99823677202 = 1 ∧ iter 189 898413094817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99823677202 ↔ P 898413094817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 52760342. -/
theorem cell16_meet : iter 41 99823677202 = iter 41 898413094817 := by
  decide +kernel
/-- Cell 17 at j = 1322: u = 224419 + 1322*262144 = 346778787, B = 199744581394, arrivals 201/144. -/
theorem cell17_arrivals :
    iter 201 199744581394 = 1 ∧ iter 144 1797701232545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199744581394 ↔ P 1797701232545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 199744581394 ≠ iter k 1797701232545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1322: u = 93347 + 1322*524288 = 693202083, B = 399284399890, arrivals 183/183. -/
theorem cell18_arrivals :
    iter 183 399284399890 = 1 ∧ iter 183 3593559599009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399284399890 ↔ P 3593559599009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 74, value 39170. -/
theorem cell18_meet : iter 74 399284399890 = iter 74 3593559599009 := by
  decide +kernel
/-- Cell 28 at j = 1322: u = 409824419 + 1322*452984832 = 599255772323, B = 345171324858130, arrivals 253/253. -/
theorem cell28_arrivals :
    iter 253 345171324858130 = 1 ∧ iter 253 3106541923723169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345171324858130 ↔ P 3106541923723169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 176, value 389. -/
theorem cell28_meet : iter 176 345171324858130 = iter 176 3106541923723169 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1322: [1, 4, 7, 10, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3046546 ≠ iter k 27418913 ∧
    iter k 24378130 ≠ iter k 219403169 ∧
    iter k 194957074 ≠ iter k 1754613665 ∧
    iter k 1559588626 ≠ iter k 14036297633 ∧
    iter k 3119673106 ≠ iter k 28077057953 ∧
    iter k 12477820690 ≠ iter k 112300386209 ∧
    iter k 199744581394 ≠ iter k 1797701232545 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1322

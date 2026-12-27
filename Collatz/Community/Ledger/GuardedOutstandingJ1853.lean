set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1853.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1853, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1853 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1853.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1853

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










/-- Cell 0 at j = 1853: u = 0 + 1853*2 = 3706, B = 2134738, arrivals 67/175. -/
theorem cell0_arrivals :
    iter 67 2134738 = 1 ∧ iter 175 19212641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2134738 ↔ P 19212641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 174, value 2. -/
theorem cell0_meet : iter 174 2134738 = iter 174 19212641 := by
  decide +kernel
/-- Cell 1 at j = 1853: u = 1 + 1853*4 = 7413, B = 4269970, arrivals 68/157. -/
theorem cell1_arrivals :
    iter 68 4269970 = 1 ∧ iter 157 38429729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4269970 ↔ P 38429729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4269970 ≠ iter k 38429729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1853: u = 7 + 1853*8 = 14831, B = 8542738, arrivals 158/158. -/
theorem cell2_arrivals :
    iter 158 8542738 = 1 ∧ iter 158 76884641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8542738 ↔ P 76884641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 92, value 47. -/
theorem cell2_meet : iter 92 8542738 = iter 92 76884641 := by
  decide +kernel
/-- Cell 3 at j = 1853: u = 11 + 1853*16 = 29659, B = 17083666, arrivals 105/159. -/
theorem cell3_arrivals :
    iter 105 17083666 = 1 ∧ iter 159 153752993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17083666 ↔ P 153752993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 17083666 = iter 158 153752993 := by
  decide +kernel
/-- Cell 4 at j = 1853: u = 19 + 1853*32 = 59315, B = 34165522, arrivals 160/87. -/
theorem cell4_arrivals :
    iter 160 34165522 = 1 ∧ iter 87 307489697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34165522 ↔ P 307489697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34165522 ≠ iter k 307489697 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1853: u = 3 + 1853*64 = 118595, B = 68310802, arrivals 180/188. -/
theorem cell5_arrivals :
    iter 180 68310802 = 1 ∧ iter 188 614797217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68310802 ↔ P 614797217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 187, value 2. -/
theorem cell5_meet : iter 187 68310802 = iter 187 614797217 := by
  decide +kernel
/-- Cell 6 at j = 1853: u = 99 + 1853*128 = 237283, B = 136675090, arrivals 162/143. -/
theorem cell6_arrivals :
    iter 162 136675090 = 1 ∧ iter 143 1230075809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136675090 ↔ P 1230075809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 136675090 ≠ iter k 1230075809 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1853: u = 35 + 1853*256 = 474403, B = 273256210, arrivals 182/182. -/
theorem cell7_arrivals :
    iter 182 273256210 = 1 ∧ iter 182 2459305889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273256210 ↔ P 2459305889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 8655761. -/
theorem cell7_meet : iter 24 273256210 = iter 24 2459305889 := by
  decide +kernel
/-- Cell 8 at j = 1853: u = 419 + 1853*512 = 949155, B = 546713362, arrivals 91/110. -/
theorem cell8_arrivals :
    iter 91 546713362 = 1 ∧ iter 110 4920420257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546713362 ↔ P 4920420257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 546713362 ≠ iter k 4920420257 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1853: u = 675 + 1853*1024 = 1898147, B = 1093332754, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 1093332754 = 1 ∧ iter 111 9839994785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093332754 ↔ P 9839994785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 7305356. -/
theorem cell9_meet : iter 31 1093332754 = iter 31 9839994785 := by
  decide +kernel
/-- Cell 10 at j = 1853: u = 163 + 1853*2048 = 3795107, B = 2185981714, arrivals 147/93. -/
theorem cell10_arrivals :
    iter 147 2185981714 = 1 ∧ iter 93 19673835425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2185981714 ↔ P 19673835425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2185981714 = iter 146 19673835425 := by
  decide +kernel
/-- Cell 11 at j = 1853: u = 1187 + 1853*4096 = 7591075, B = 4372459282, arrivals 129/110. -/
theorem cell11_arrivals :
    iter 129 4372459282 = 1 ∧ iter 110 39352133537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4372459282 ↔ P 39352133537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4372459282 ≠ iter k 39352133537 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1853: u = 7331 + 1853*8192 = 15187107, B = 8747773714, arrivals 111/263. -/
theorem cell12_arrivals :
    iter 111 8747773714 = 1 ∧ iter 263 78729963425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8747773714 ↔ P 78729963425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 262, value 2. -/
theorem cell12_meet : iter 262 8747773714 = iter 262 78729963425 := by
  decide +kernel
/-- Cell 13 at j = 1853: u = 3235 + 1853*16384 = 30362787, B = 17488965394, arrivals 207/207. -/
theorem cell13_arrivals :
    iter 207 17488965394 = 1 ∧ iter 207 157400688545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17488965394 ↔ P 157400688545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 81, value 2374373. -/
theorem cell13_meet : iter 81 17488965394 = iter 81 157400688545 := by
  decide +kernel
/-- Cell 14 at j = 1853: u = 11427 + 1853*32768 = 60730531, B = 34980785938, arrivals 113/113. -/
theorem cell14_arrivals :
    iter 113 34980785938 = 1 ∧ iter 113 314827073441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34980785938 ↔ P 314827073441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 98605766. -/
theorem cell14_meet : iter 37 34980785938 = iter 37 314827073441 := by
  decide +kernel
/-- Cell 16 at j = 1853: u = 27811 + 1853*131072 = 242904227, B = 139912834834, arrivals 199/172. -/
theorem cell16_arrivals :
    iter 199 139912834834 = 1 ∧ iter 172 1259215513505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139912834834 ↔ P 1259215513505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 139912834834 ≠ iter k 1259215513505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1853: u = 224419 + 1853*262144 = 485977251, B = 279922896658, arrivals 173/200. -/
theorem cell17_arrivals :
    iter 173 279922896658 = 1 ∧ iter 200 2519306069921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279922896658 ↔ P 2519306069921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 279922896658 ≠ iter k 2519306069921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1853: u = 93347 + 1853*524288 = 971599011, B = 559641030418, arrivals 193/155. -/
theorem cell18_arrivals :
    iter 193 559641030418 = 1 ∧ iter 155 5036769273761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559641030418 ↔ P 5036769273761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 192, value 2. -/
theorem cell18_meet : iter 192 559641030418 = iter 192 5036769273761 := by
  decide +kernel
/-- Cell 28 at j = 1853: u = 409824419 + 1853*452984832 = 839790718115, B = 483719453634322, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 483719453634322 = 1 ∧ iter 206 4353475082708897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483719453634322 ↔ P 4353475082708897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 124, value 964163. -/
theorem cell28_meet : iter 124 483719453634322 = iter 124 4353475082708897 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1853: [1, 4, 6, 8, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4269970 ≠ iter k 38429729 ∧
    iter k 34165522 ≠ iter k 307489697 ∧
    iter k 136675090 ≠ iter k 1230075809 ∧
    iter k 546713362 ≠ iter k 4920420257 ∧
    iter k 4372459282 ≠ iter k 39352133537 ∧
    iter k 139912834834 ≠ iter k 1259215513505 ∧
    iter k 279922896658 ≠ iter k 2519306069921 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1853

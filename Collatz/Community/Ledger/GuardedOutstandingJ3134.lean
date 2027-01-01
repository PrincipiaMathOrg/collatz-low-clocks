set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3134.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3134, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3134 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3134.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3134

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










/-- Cell 0 at j = 3134: u = 0 + 3134*2 = 6268, B = 3610450, arrivals 152/171. -/
theorem cell0_arrivals :
    iter 152 3610450 = 1 ∧ iter 171 32494049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3610450 ↔ P 32494049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3610450 ≠ iter k 32494049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3134: u = 1 + 3134*4 = 12537, B = 7221394, arrivals 80/80. -/
theorem cell1_arrivals :
    iter 80 7221394 = 1 ∧ iter 80 64992545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7221394 ↔ P 64992545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 6032. -/
theorem cell1_meet : iter 34 7221394 = iter 34 64992545 := by
  decide +kernel
/-- Cell 2 at j = 3134: u = 7 + 3134*8 = 25079, B = 14445586, arrivals 127/192. -/
theorem cell2_arrivals :
    iter 127 14445586 = 1 ∧ iter 192 130010273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14445586 ↔ P 130010273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14445586 ≠ iter k 130010273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3134: u = 11 + 3134*16 = 50155, B = 28889362, arrivals 193/193. -/
theorem cell3_arrivals :
    iter 193 28889362 = 1 ∧ iter 193 260004257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28889362 ↔ P 260004257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 488612. -/
theorem cell3_meet : iter 36 28889362 = iter 36 260004257 := by
  decide +kernel
/-- Cell 4 at j = 3134: u = 19 + 3134*32 = 100307, B = 57776914, arrivals 67/67. -/
theorem cell4_arrivals :
    iter 67 57776914 = 1 ∧ iter 67 519992225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57776914 ↔ P 519992225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 227. -/
theorem cell4_meet : iter 56 57776914 = iter 56 519992225 := by
  decide +kernel
/-- Cell 5 at j = 3134: u = 3 + 3134*64 = 200579, B = 115533586, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 115533586 = 1 ∧ iter 157 1039802273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115533586 ↔ P 1039802273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 366383. -/
theorem cell5_meet : iter 40 115533586 = iter 40 1039802273 := by
  decide +kernel
/-- Cell 6 at j = 3134: u = 99 + 3134*128 = 401251, B = 231120658, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 231120658 = 1 ∧ iter 158 2080085921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231120658 ↔ P 2080085921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 231905. -/
theorem cell6_meet : iter 48 231120658 = iter 48 2080085921 := by
  decide +kernel
/-- Cell 7 at j = 3134: u = 35 + 3134*256 = 802339, B = 462147346, arrivals 178/132. -/
theorem cell7_arrivals :
    iter 178 462147346 = 1 ∧ iter 132 4159326113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462147346 ↔ P 4159326113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 177, value 2. -/
theorem cell7_meet : iter 177 462147346 = iter 177 4159326113 := by
  decide +kernel
/-- Cell 8 at j = 3134: u = 419 + 3134*512 = 1605027, B = 924495634, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 924495634 = 1 ∧ iter 160 8320460705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924495634 ↔ P 8320460705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 104123198. -/
theorem cell8_meet : iter 19 924495634 = iter 19 8320460705 := by
  decide +kernel
/-- Cell 9 at j = 3134: u = 675 + 3134*1024 = 3209891, B = 1848897298, arrivals 134/161. -/
theorem cell9_arrivals :
    iter 134 1848897298 = 1 ∧ iter 161 16640075681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1848897298 ↔ P 16640075681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1848897298 ≠ iter k 16640075681 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3134: u = 163 + 3134*2048 = 6418595, B = 3697110802, arrivals 135/189. -/
theorem cell10_arrivals :
    iter 135 3697110802 = 1 ∧ iter 189 33273997217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3697110802 ↔ P 33273997217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3697110802 = iter 188 33273997217 := by
  decide +kernel
/-- Cell 11 at j = 3134: u = 1187 + 3134*4096 = 12838051, B = 7394717458, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 7394717458 = 1 ∧ iter 182 66552457121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7394717458 ↔ P 66552457121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 108803. -/
theorem cell11_meet : iter 127 7394717458 = iter 127 66552457121 := by
  decide +kernel
/-- Cell 12 at j = 3134: u = 7331 + 3134*8192 = 25681059, B = 14792290066, arrivals 137/191. -/
theorem cell12_arrivals :
    iter 137 14792290066 = 1 ∧ iter 191 133130610593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14792290066 ↔ P 133130610593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 14792290066 = iter 190 133130610593 := by
  decide +kernel
/-- Cell 13 at j = 3134: u = 3235 + 3134*16384 = 51350691, B = 29577998098, arrivals 146/184. -/
theorem cell13_arrivals :
    iter 146 29577998098 = 1 ∧ iter 184 266201982881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29577998098 ↔ P 266201982881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 29577998098 = iter 183 266201982881 := by
  decide +kernel
/-- Cell 14 at j = 3134: u = 11427 + 3134*32768 = 102706339, B = 59158851346, arrivals 166/185. -/
theorem cell14_arrivals :
    iter 166 59158851346 = 1 ∧ iter 185 532429662113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59158851346 ↔ P 532429662113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59158851346 ≠ iter k 532429662113 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3134: u = 27811 + 3134*131072 = 410807459, B = 236625096466, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 236625096466 = 1 ∧ iter 187 2129625868193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236625096466 ↔ P 2129625868193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 20. -/
theorem cell16_meet : iter 181 236625096466 = iter 181 2129625868193 := by
  decide +kernel
/-- Cell 17 at j = 3134: u = 224419 + 3134*262144 = 821783715, B = 473347419922, arrivals 177/188. -/
theorem cell17_arrivals :
    iter 177 473347419922 = 1 ∧ iter 188 4260126779297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473347419922 ↔ P 4260126779297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 473347419922 ≠ iter k 4260126779297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3134: u = 93347 + 3134*524288 = 1643211939, B = 946490076946, arrivals 189/197. -/
theorem cell18_arrivals :
    iter 189 946490076946 = 1 ∧ iter 197 8518410692513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946490076946 ↔ P 8518410692513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 946490076946 = iter 196 8518410692513 := by
  decide +kernel
/-- Cell 28 at j = 3134: u = 409824419 + 3134*452984832 = 1420064287907, B = 817957029834514, arrivals 240/202. -/
theorem cell28_arrivals :
    iter 240 817957029834514 = 1 ∧ iter 202 7361613268510625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817957029834514 ↔ P 7361613268510625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 817957029834514 = iter 239 7361613268510625 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3134: [0, 2, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3610450 ≠ iter k 32494049 ∧
    iter k 14445586 ≠ iter k 130010273 ∧
    iter k 1848897298 ≠ iter k 16640075681 ∧
    iter k 59158851346 ≠ iter k 532429662113 ∧
    iter k 473347419922 ≠ iter k 4260126779297 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3134

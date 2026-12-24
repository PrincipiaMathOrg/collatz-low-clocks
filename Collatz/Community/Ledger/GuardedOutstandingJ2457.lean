set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2457.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2457, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2457 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2457.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2457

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










/-- Cell 0 at j = 2457: u = 0 + 2457*2 = 4914, B = 2830546, arrivals 215/101. -/
theorem cell0_arrivals :
    iter 215 2830546 = 1 ∧ iter 101 25474913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2830546 ↔ P 25474913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 214, value 2. -/
theorem cell0_meet : iter 214 2830546 = iter 214 25474913 := by
  decide +kernel
/-- Cell 1 at j = 2457: u = 1 + 2457*4 = 9829, B = 5661586, arrivals 75/170. -/
theorem cell1_arrivals :
    iter 75 5661586 = 1 ∧ iter 170 50954273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5661586 ↔ P 50954273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5661586 ≠ iter k 50954273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2457: u = 7 + 2457*8 = 19663, B = 11325970, arrivals 141/141. -/
theorem cell2_arrivals :
    iter 141 11325970 = 1 ∧ iter 141 101933729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11325970 ↔ P 101933729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 129449. -/
theorem cell2_meet : iter 54 11325970 = iter 54 101933729 := by
  decide +kernel
/-- Cell 3 at j = 2457: u = 11 + 2457*16 = 39323, B = 22650130, arrivals 226/172. -/
theorem cell3_arrivals :
    iter 226 22650130 = 1 ∧ iter 172 203851169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22650130 ↔ P 203851169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 225, value 2. -/
theorem cell3_meet : iter 225 22650130 = iter 225 203851169 := by
  decide +kernel
/-- Cell 4 at j = 2457: u = 19 + 2457*32 = 78643, B = 45298450, arrivals 105/105. -/
theorem cell4_arrivals :
    iter 105 45298450 = 1 ∧ iter 105 407686049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45298450 ↔ P 407686049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 49, value 22727. -/
theorem cell4_meet : iter 49 45298450 = iter 49 407686049 := by
  decide +kernel
/-- Cell 5 at j = 2457: u = 3 + 2457*64 = 157251, B = 90576658, arrivals 144/106. -/
theorem cell5_arrivals :
    iter 144 90576658 = 1 ∧ iter 106 815189921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90576658 ↔ P 815189921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 90576658 = iter 143 815189921 := by
  decide +kernel
/-- Cell 6 at j = 2457: u = 99 + 2457*128 = 314595, B = 181206802, arrivals 183/80. -/
theorem cell6_arrivals :
    iter 183 181206802 = 1 ∧ iter 80 1630861217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181206802 ↔ P 1630861217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 181206802 ≠ iter k 1630861217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2457: u = 35 + 2457*256 = 629027, B = 362319634, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 362319634 = 1 ∧ iter 146 3260876705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362319634 ↔ P 3260876705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 54409313. -/
theorem cell7_meet : iter 17 362319634 = iter 17 3260876705 := by
  decide +kernel
/-- Cell 8 at j = 2457: u = 419 + 2457*512 = 1258403, B = 724840210, arrivals 250/109. -/
theorem cell8_arrivals :
    iter 250 724840210 = 1 ∧ iter 109 6523561889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724840210 ↔ P 6523561889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 724840210 ≠ iter k 6523561889 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2457: u = 675 + 2457*1024 = 2516643, B = 1449586450, arrivals 232/83. -/
theorem cell9_arrivals :
    iter 232 1449586450 = 1 ∧ iter 83 13046278049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1449586450 ↔ P 13046278049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1449586450 ≠ iter k 13046278049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2457: u = 163 + 2457*2048 = 5032099, B = 2898489106, arrivals 111/149. -/
theorem cell10_arrivals :
    iter 111 2898489106 = 1 ∧ iter 149 26086401953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2898489106 ↔ P 26086401953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 2898489106 = iter 148 26086401953 := by
  decide +kernel
/-- Cell 11 at j = 2457: u = 1187 + 2457*4096 = 10065059, B = 5797474066, arrivals 226/226. -/
theorem cell11_arrivals :
    iter 226 5797474066 = 1 ∧ iter 226 52177266593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5797474066 ↔ P 52177266593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 137732123. -/
theorem cell11_meet : iter 26 5797474066 = iter 26 52177266593 := by
  decide +kernel
/-- Cell 12 at j = 2457: u = 7331 + 2457*8192 = 20135075, B = 11597803282, arrivals 151/197. -/
theorem cell12_arrivals :
    iter 151 11597803282 = 1 ∧ iter 197 104380229537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11597803282 ↔ P 104380229537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 11597803282 = iter 196 104380229537 := by
  decide +kernel
/-- Cell 13 at j = 2457: u = 3235 + 2457*16384 = 40258723, B = 23189024530, arrivals 152/182. -/
theorem cell13_arrivals :
    iter 152 23189024530 = 1 ∧ iter 182 208701220769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23189024530 ↔ P 208701220769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 181, value 2. -/
theorem cell13_meet : iter 181 23189024530 = iter 181 208701220769 := by
  decide +kernel
/-- Cell 14 at j = 2457: u = 11427 + 2457*32768 = 80522403, B = 46380904210, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 46380904210 = 1 ∧ iter 153 417428137889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46380904210 ↔ P 417428137889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 71, value 2948321. -/
theorem cell14_meet : iter 71 46380904210 = iter 71 417428137889 := by
  decide +kernel
/-- Cell 16 at j = 2457: u = 27811 + 2457*131072 = 322071715, B = 185513307922, arrivals 117/117. -/
theorem cell16_arrivals :
    iter 117 185513307922 = 1 ∧ iter 117 1669619771297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185513307922 ↔ P 1669619771297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 103295828. -/
theorem cell16_meet : iter 33 185513307922 = iter 33 1669619771297 := by
  decide +kernel
/-- Cell 17 at j = 2457: u = 224419 + 2457*262144 = 644312227, B = 371123842834, arrivals 148/259. -/
theorem cell17_arrivals :
    iter 148 371123842834 = 1 ∧ iter 259 3340114585505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371123842834 ↔ P 3340114585505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 371123842834 ≠ iter k 3340114585505 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2457: u = 93347 + 2457*524288 = 1288268963, B = 742042922770, arrivals 187/241. -/
theorem cell18_arrivals :
    iter 187 742042922770 = 1 ∧ iter 241 6678386304929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742042922770 ↔ P 6678386304929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 240, value 2. -/
theorem cell18_meet : iter 240 742042922770 = iter 240 6678386304929 := by
  decide +kernel
/-- Cell 28 at j = 2457: u = 409824419 + 2457*452984832 = 1113393556643, B = 641314688626450, arrivals 192/192. -/
theorem cell28_arrivals :
    iter 192 641314688626450 = 1 ∧ iter 192 5771832197638049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641314688626450 ↔ P 5771832197638049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 133909122449. -/
theorem cell28_meet : iter 36 641314688626450 = iter 36 5771832197638049 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2457: [1, 6, 8, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5661586 ≠ iter k 50954273 ∧
    iter k 181206802 ≠ iter k 1630861217 ∧
    iter k 724840210 ≠ iter k 6523561889 ∧
    iter k 1449586450 ≠ iter k 13046278049 ∧
    iter k 371123842834 ≠ iter k 3340114585505 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2457

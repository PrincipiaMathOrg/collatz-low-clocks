set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 544.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 544, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 544 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 544.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ544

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










/-- Cell 0 at j = 544: u = 0 + 544*2 = 1088, B = 626770, arrivals 140/197. -/
theorem cell0_arrivals :
    iter 140 626770 = 1 ∧ iter 197 5640929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626770 ↔ P 5640929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 626770 ≠ iter k 5640929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 544: u = 1 + 544*4 = 2177, B = 1254034, arrivals 179/133. -/
theorem cell1_arrivals :
    iter 179 1254034 = 1 ∧ iter 133 11286305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1254034 ↔ P 11286305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 178, value 2. -/
theorem cell1_meet : iter 178 1254034 = iter 178 11286305 := by
  decide +kernel
/-- Cell 2 at j = 544: u = 7 + 544*8 = 4359, B = 2510866, arrivals 107/199. -/
theorem cell2_arrivals :
    iter 107 2510866 = 1 ∧ iter 199 22597793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2510866 ↔ P 22597793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 198, value 2. -/
theorem cell2_meet : iter 198 2510866 = iter 198 22597793 := by
  decide +kernel
/-- Cell 3 at j = 544: u = 11 + 544*16 = 8715, B = 5019922, arrivals 127/108. -/
theorem cell3_arrivals :
    iter 127 5019922 = 1 ∧ iter 108 45179297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5019922 ↔ P 45179297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5019922 ≠ iter k 45179297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 544: u = 19 + 544*32 = 17427, B = 10038034, arrivals 109/109. -/
theorem cell4_arrivals :
    iter 109 10038034 = 1 ∧ iter 109 90342305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10038034 ↔ P 90342305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 86, value 1154. -/
theorem cell4_meet : iter 86 10038034 = iter 86 90342305 := by
  decide +kernel
/-- Cell 5 at j = 544: u = 3 + 544*64 = 34819, B = 20055826, arrivals 118/118. -/
theorem cell5_arrivals :
    iter 118 20055826 = 1 ∧ iter 118 180502433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20055826 ↔ P 180502433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 5082365. -/
theorem cell5_meet : iter 21 20055826 = iter 21 180502433 := by
  decide +kernel
/-- Cell 6 at j = 544: u = 99 + 544*128 = 69731, B = 40165138, arrivals 184/184. -/
theorem cell6_arrivals :
    iter 184 40165138 = 1 ∧ iter 184 361486241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40165138 ↔ P 361486241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 49, value 544070. -/
theorem cell6_meet : iter 49 40165138 = iter 49 361486241 := by
  decide +kernel
/-- Cell 7 at j = 544: u = 35 + 544*256 = 139299, B = 80236306, arrivals 185/185. -/
theorem cell7_arrivals :
    iter 185 80236306 = 1 ∧ iter 185 722126753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80236306 ↔ P 722126753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8032691. -/
theorem cell7_meet : iter 16 80236306 = iter 16 722126753 := by
  decide +kernel
/-- Cell 8 at j = 544: u = 419 + 544*512 = 278947, B = 160673554, arrivals 83/83. -/
theorem cell8_arrivals :
    iter 83 160673554 = 1 ∧ iter 83 1446061985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160673554 ↔ P 1446061985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 12064124. -/
theorem cell8_meet : iter 18 160673554 = iter 18 1446061985 := by
  decide +kernel
/-- Cell 9 at j = 544: u = 675 + 544*1024 = 557731, B = 321253138, arrivals 141/187. -/
theorem cell9_arrivals :
    iter 141 321253138 = 1 ∧ iter 187 2891278241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321253138 ↔ P 2891278241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 186, value 2. -/
theorem cell9_meet : iter 186 321253138 = iter 186 2891278241 := by
  decide +kernel
/-- Cell 10 at j = 544: u = 163 + 544*2048 = 1114275, B = 641822482, arrivals 123/131. -/
theorem cell10_arrivals :
    iter 123 641822482 = 1 ∧ iter 131 5776402337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641822482 ↔ P 5776402337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 130, value 2. -/
theorem cell10_meet : iter 130 641822482 = iter 130 5776402337 := by
  decide +kernel
/-- Cell 11 at j = 544: u = 1187 + 544*4096 = 2229411, B = 1284140818, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 1284140818 = 1 ∧ iter 132 11557267361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1284140818 ↔ P 11557267361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 2446130. -/
theorem cell11_meet : iter 55 1284140818 = iter 55 11557267361 := by
  decide +kernel
/-- Cell 12 at j = 544: u = 7331 + 544*8192 = 4463779, B = 2571136786, arrivals 171/190. -/
theorem cell12_arrivals :
    iter 171 2571136786 = 1 ∧ iter 190 23140231073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2571136786 ↔ P 23140231073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2571136786 ≠ iter k 23140231073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 544: u = 3235 + 544*16384 = 8916131, B = 5135691538, arrivals 118/172. -/
theorem cell13_arrivals :
    iter 118 5135691538 = 1 ∧ iter 172 46221223841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5135691538 ↔ P 46221223841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 5135691538 = iter 171 46221223841 := by
  decide +kernel
/-- Cell 14 at j = 544: u = 11427 + 544*32768 = 17837219, B = 10274238226, arrivals 135/173. -/
theorem cell14_arrivals :
    iter 135 10274238226 = 1 ∧ iter 173 92468144033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10274238226 ↔ P 92468144033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 172, value 2. -/
theorem cell14_meet : iter 172 10274238226 = iter 172 92468144033 := by
  decide +kernel
/-- Cell 16 at j = 544: u = 27811 + 544*131072 = 71330979, B = 41086643986, arrivals 121/175. -/
theorem cell16_arrivals :
    iter 121 41086643986 = 1 ∧ iter 175 369779795873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41086643986 ↔ P 369779795873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 174, value 2. -/
theorem cell16_meet : iter 174 41086643986 = iter 174 369779795873 := by
  decide +kernel
/-- Cell 17 at j = 544: u = 224419 + 544*262144 = 142830755, B = 82270514962, arrivals 141/176. -/
theorem cell17_arrivals :
    iter 141 82270514962 = 1 ∧ iter 176 740434634657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82270514962 ↔ P 740434634657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 82270514962 ≠ iter k 740434634657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 544: u = 93347 + 544*524288 = 285306019, B = 164336267026, arrivals 253/177. -/
theorem cell18_arrivals :
    iter 253 164336267026 = 1 ∧ iter 177 1479026403233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164336267026 ↔ P 1479026403233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 252, value 2. -/
theorem cell18_meet : iter 252 164336267026 = iter 252 1479026403233 := by
  decide +kernel
/-- Cell 28 at j = 544: u = 409824419 + 544*452984832 = 246833573027, B = 142176138063634, arrivals 209/247. -/
theorem cell28_arrivals :
    iter 209 142176138063634 = 1 ∧ iter 247 1279585242572705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142176138063634 ↔ P 1279585242572705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 142176138063634 = iter 246 1279585242572705 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 544: [0, 3, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 626770 ≠ iter k 5640929 ∧
    iter k 5019922 ≠ iter k 45179297 ∧
    iter k 2571136786 ≠ iter k 23140231073 ∧
    iter k 82270514962 ≠ iter k 740434634657 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ544

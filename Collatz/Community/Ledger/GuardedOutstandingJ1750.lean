set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1750.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1750, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1750 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1750.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1750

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










/-- Cell 0 at j = 1750: u = 0 + 1750*2 = 3500, B = 2016082, arrivals 205/148. -/
theorem cell0_arrivals :
    iter 205 2016082 = 1 ∧ iter 148 18144737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2016082 ↔ P 18144737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2016082 ≠ iter k 18144737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1750: u = 1 + 1750*4 = 7001, B = 4032658, arrivals 84/65. -/
theorem cell1_arrivals :
    iter 84 4032658 = 1 ∧ iter 65 36293921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4032658 ↔ P 36293921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4032658 ≠ iter k 36293921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1750: u = 7 + 1750*8 = 14007, B = 8068114, arrivals 66/272. -/
theorem cell2_arrivals :
    iter 66 8068114 = 1 ∧ iter 272 72613025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8068114 ↔ P 72613025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 271, value 2. -/
theorem cell2_meet : iter 271 8068114 = iter 271 72613025 := by
  decide +kernel
/-- Cell 3 at j = 1750: u = 11 + 1750*16 = 28011, B = 16134418, arrivals 67/208. -/
theorem cell3_arrivals :
    iter 67 16134418 = 1 ∧ iter 208 145209761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16134418 ↔ P 145209761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16134418 ≠ iter k 145209761 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1750: u = 19 + 1750*32 = 56019, B = 32267026, arrivals 152/152. -/
theorem cell4_arrivals :
    iter 152 32267026 = 1 ∧ iter 152 290403233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32267026 ↔ P 290403233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 65, value 1622. -/
theorem cell4_meet : iter 65 32267026 = iter 65 290403233 := by
  decide +kernel
/-- Cell 5 at j = 1750: u = 3 + 1750*64 = 112003, B = 64513810, arrivals 153/172. -/
theorem cell5_arrivals :
    iter 153 64513810 = 1 ∧ iter 172 580624289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64513810 ↔ P 580624289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64513810 ≠ iter k 580624289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1750: u = 99 + 1750*128 = 224099, B = 129081106, arrivals 97/149. -/
theorem cell6_arrivals :
    iter 97 129081106 = 1 ∧ iter 149 1161729953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129081106 ↔ P 1161729953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 148, value 2. -/
theorem cell6_meet : iter 148 129081106 = iter 148 1161729953 := by
  decide +kernel
/-- Cell 7 at j = 1750: u = 35 + 1750*256 = 448035, B = 258068242, arrivals 220/174. -/
theorem cell7_arrivals :
    iter 220 258068242 = 1 ∧ iter 174 2322614177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258068242 ↔ P 2322614177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 219, value 2. -/
theorem cell7_meet : iter 219 258068242 = iter 219 2322614177 := by
  decide +kernel
/-- Cell 8 at j = 1750: u = 419 + 1750*512 = 896419, B = 516337426, arrivals 175/99. -/
theorem cell8_arrivals :
    iter 175 516337426 = 1 ∧ iter 99 4647036833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516337426 ↔ P 4647036833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 174, value 2. -/
theorem cell8_meet : iter 174 516337426 = iter 174 4647036833 := by
  decide +kernel
/-- Cell 9 at j = 1750: u = 675 + 1750*1024 = 1792675, B = 1032580882, arrivals 222/130. -/
theorem cell9_arrivals :
    iter 222 1032580882 = 1 ∧ iter 130 9293227937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032580882 ↔ P 9293227937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 221, value 2. -/
theorem cell9_meet : iter 221 1032580882 = iter 221 9293227937 := by
  decide +kernel
/-- Cell 10 at j = 1750: u = 163 + 1750*2048 = 3584163, B = 2064477970, arrivals 101/215. -/
theorem cell10_arrivals :
    iter 101 2064477970 = 1 ∧ iter 215 18580301729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2064477970 ↔ P 18580301729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 214, value 2. -/
theorem cell10_meet : iter 214 2064477970 = iter 214 18580301729 := by
  decide +kernel
/-- Cell 11 at j = 1750: u = 1187 + 1750*4096 = 7169187, B = 4129451794, arrivals 94/178. -/
theorem cell11_arrivals :
    iter 94 4129451794 = 1 ∧ iter 178 37165066145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4129451794 ↔ P 37165066145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 4129451794 = iter 177 37165066145 := by
  decide +kernel
/-- Cell 12 at j = 1750: u = 7331 + 1750*8192 = 14343331, B = 8261758738, arrivals 133/179. -/
theorem cell12_arrivals :
    iter 133 8261758738 = 1 ∧ iter 179 74355828641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8261758738 ↔ P 74355828641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 8261758738 = iter 178 74355828641 := by
  decide +kernel
/-- Cell 13 at j = 1750: u = 3235 + 1750*16384 = 28675235, B = 16516935442, arrivals 218/188. -/
theorem cell13_arrivals :
    iter 218 16516935442 = 1 ∧ iter 188 148652418977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16516935442 ↔ P 148652418977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 217, value 2. -/
theorem cell13_meet : iter 217 16516935442 = iter 217 148652418977 := by
  decide +kernel
/-- Cell 14 at j = 1750: u = 11427 + 1750*32768 = 57355427, B = 33036726034, arrivals 173/192. -/
theorem cell14_arrivals :
    iter 173 33036726034 = 1 ∧ iter 192 297330534305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33036726034 ↔ P 297330534305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33036726034 ≠ iter k 297330534305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1750: u = 27811 + 1750*131072 = 229403811, B = 132136595218, arrivals 107/107. -/
theorem cell16_arrivals :
    iter 107 132136595218 = 1 ∧ iter 107 1189229356961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132136595218 ↔ P 1189229356961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 36416. -/
theorem cell16_meet : iter 63 132136595218 = iter 63 1189229356961 := by
  decide +kernel
/-- Cell 17 at j = 1750: u = 224419 + 1750*262144 = 458976419, B = 264370417426, arrivals 146/165. -/
theorem cell17_arrivals :
    iter 146 264370417426 = 1 ∧ iter 165 2379333756833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264370417426 ↔ P 2379333756833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 264370417426 ≠ iter k 2379333756833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1750: u = 93347 + 1750*524288 = 917597347, B = 528536071954, arrivals 231/204. -/
theorem cell18_arrivals :
    iter 231 528536071954 = 1 ∧ iter 204 4756824647585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528536071954 ↔ P 4756824647585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 528536071954 ≠ iter k 4756824647585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1750: u = 409824419 + 1750*452984832 = 793133280419, B = 456844769521426, arrivals 255/228. -/
theorem cell28_arrivals :
    iter 255 456844769521426 = 1 ∧ iter 228 4111602925692833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456844769521426 ↔ P 4111602925692833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 456844769521426 ≠ iter k 4111602925692833 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1750: [0, 1, 3, 5, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2016082 ≠ iter k 18144737 ∧
    iter k 4032658 ≠ iter k 36293921 ∧
    iter k 16134418 ≠ iter k 145209761 ∧
    iter k 64513810 ≠ iter k 580624289 ∧
    iter k 33036726034 ≠ iter k 297330534305 ∧
    iter k 264370417426 ≠ iter k 2379333756833 ∧
    iter k 528536071954 ≠ iter k 4756824647585 ∧
    iter k 456844769521426 ≠ iter k 4111602925692833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1750

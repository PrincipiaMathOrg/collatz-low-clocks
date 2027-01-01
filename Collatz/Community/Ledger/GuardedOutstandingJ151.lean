set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 151.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 151, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 151 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 151.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ151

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










/-- Cell 0 at j = 151: u = 0 + 151*2 = 302, B = 174034, arrivals 116/146. -/
theorem cell0_arrivals :
    iter 116 174034 = 1 ∧ iter 146 1566305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174034 ↔ P 1566305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 174034 = iter 145 1566305 := by
  decide +kernel
/-- Cell 1 at j = 151: u = 1 + 151*4 = 605, B = 348562, arrivals 52/90. -/
theorem cell1_arrivals :
    iter 52 348562 = 1 ∧ iter 90 3137057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348562 ↔ P 3137057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 2. -/
theorem cell1_meet : iter 89 348562 = iter 89 3137057 := by
  decide +kernel
/-- Cell 2 at j = 151: u = 7 + 151*8 = 1215, B = 699922, arrivals 72/148. -/
theorem cell2_arrivals :
    iter 72 699922 = 1 ∧ iter 148 6299297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699922 ↔ P 6299297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 699922 = iter 147 6299297 := by
  decide +kernel
/-- Cell 3 at j = 151: u = 11 + 151*16 = 2427, B = 1398034, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 1398034 = 1 ∧ iter 92 12582305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1398034 ↔ P 12582305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 227252. -/
theorem cell3_meet : iter 47 1398034 = iter 47 12582305 := by
  decide +kernel
/-- Cell 4 at j = 151: u = 19 + 151*32 = 4851, B = 2794258, arrivals 104/196. -/
theorem cell4_arrivals :
    iter 104 2794258 = 1 ∧ iter 196 25148321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2794258 ↔ P 25148321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 195, value 2. -/
theorem cell4_meet : iter 195 2794258 = iter 195 25148321 := by
  decide +kernel
/-- Cell 5 at j = 151: u = 3 + 151*64 = 9667, B = 5568274, arrivals 151/140. -/
theorem cell5_arrivals :
    iter 151 5568274 = 1 ∧ iter 140 50114465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5568274 ↔ P 50114465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 5568274 ≠ iter k 50114465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 151: u = 99 + 151*128 = 19427, B = 11190034, arrivals 179/152. -/
theorem cell6_arrivals :
    iter 179 11190034 = 1 ∧ iter 152 100710305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11190034 ↔ P 100710305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 11190034 ≠ iter k 100710305 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 151: u = 35 + 151*256 = 38691, B = 22286098, arrivals 199/107. -/
theorem cell7_arrivals :
    iter 199 22286098 = 1 ∧ iter 107 200574881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22286098 ↔ P 200574881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 198, value 2. -/
theorem cell7_meet : iter 198 22286098 = iter 198 200574881 := by
  decide +kernel
/-- Cell 8 at j = 151: u = 419 + 151*512 = 77731, B = 44773138, arrivals 62/238. -/
theorem cell8_arrivals :
    iter 62 44773138 = 1 ∧ iter 238 402958241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44773138 ↔ P 402958241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 237, value 2. -/
theorem cell8_meet : iter 237 44773138 = iter 237 402958241 := by
  decide +kernel
/-- Cell 9 at j = 151: u = 675 + 151*1024 = 155299, B = 89452306, arrivals 98/125. -/
theorem cell9_arrivals :
    iter 98 89452306 = 1 ∧ iter 125 805070753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89452306 ↔ P 805070753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 89452306 ≠ iter k 805070753 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 151: u = 163 + 151*2048 = 309411, B = 178220818, arrivals 126/83. -/
theorem cell10_arrivals :
    iter 126 178220818 = 1 ∧ iter 83 1603987361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178220818 ↔ P 1603987361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 178220818 ≠ iter k 1603987361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 151: u = 1187 + 151*4096 = 619683, B = 356937490, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 356937490 = 1 ∧ iter 157 3212437409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356937490 ↔ P 3212437409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 3223334. -/
theorem cell11_meet : iter 48 356937490 = iter 48 3212437409 := by
  decide +kernel
/-- Cell 12 at j = 151: u = 7331 + 151*8192 = 1244323, B = 716730130, arrivals 185/131. -/
theorem cell12_arrivals :
    iter 185 716730130 = 1 ∧ iter 131 6450571169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716730130 ↔ P 6450571169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 716730130 = iter 184 6450571169 := by
  decide +kernel
/-- Cell 13 at j = 151: u = 3235 + 151*16384 = 2477219, B = 1426878226, arrivals 140/132. -/
theorem cell13_arrivals :
    iter 140 1426878226 = 1 ∧ iter 132 12841904033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1426878226 ↔ P 12841904033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 139, value 2. -/
theorem cell13_meet : iter 139 1426878226 = iter 139 12841904033 := by
  decide +kernel
/-- Cell 14 at j = 151: u = 11427 + 151*32768 = 4959395, B = 2856611602, arrivals 160/187. -/
theorem cell14_arrivals :
    iter 160 2856611602 = 1 ∧ iter 187 25709504417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2856611602 ↔ P 25709504417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2856611602 ≠ iter k 25709504417 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 151: u = 27811 + 151*131072 = 19819683, B = 11416137490, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 11416137490 = 1 ∧ iter 119 102745237409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11416137490 ↔ P 102745237409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 103, value 7274. -/
theorem cell16_meet : iter 103 11416137490 = iter 103 102745237409 := by
  decide +kernel
/-- Cell 17 at j = 151: u = 224419 + 151*262144 = 39808163, B = 22929501970, arrivals 133/190. -/
theorem cell17_arrivals :
    iter 133 22929501970 = 1 ∧ iter 190 206365517729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22929501970 ↔ P 206365517729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 22929501970 ≠ iter k 206365517729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 151: u = 93347 + 151*524288 = 79260835, B = 45654241042, arrivals 156/218. -/
theorem cell18_arrivals :
    iter 156 45654241042 = 1 ∧ iter 218 410888169377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45654241042 ↔ P 410888169377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 217, value 2. -/
theorem cell18_meet : iter 217 45654241042 = iter 217 410888169377 := by
  decide +kernel
/-- Cell 28 at j = 151: u = 409824419 + 151*452984832 = 68810534051, B = 39634867613458, arrivals 191/234. -/
theorem cell28_arrivals :
    iter 191 39634867613458 = 1 ∧ iter 234 356713808521121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39634867613458 ↔ P 356713808521121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 39634867613458 ≠ iter k 356713808521121 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 151: [5, 6, 9, 10, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5568274 ≠ iter k 50114465 ∧
    iter k 11190034 ≠ iter k 100710305 ∧
    iter k 89452306 ≠ iter k 805070753 ∧
    iter k 178220818 ≠ iter k 1603987361 ∧
    iter k 2856611602 ≠ iter k 25709504417 ∧
    iter k 22929501970 ≠ iter k 206365517729 ∧
    iter k 39634867613458 ≠ iter k 356713808521121 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ151

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2896.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2896, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2896 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2896.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2896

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










/-- Cell 0 at j = 2896: u = 0 + 2896*2 = 5792, B = 3336274, arrivals 93/93. -/
theorem cell0_arrivals :
    iter 93 3336274 = 1 ∧ iter 93 30026465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3336274 ↔ P 30026465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 82, value 227. -/
theorem cell0_meet : iter 82 3336274 = iter 82 30026465 := by
  decide +kernel
/-- Cell 1 at j = 2896: u = 1 + 2896*4 = 11585, B = 6673042, arrivals 80/210. -/
theorem cell1_arrivals :
    iter 80 6673042 = 1 ∧ iter 210 60057377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6673042 ↔ P 60057377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 209, value 2. -/
theorem cell1_meet : iter 209 6673042 = iter 209 60057377 := by
  decide +kernel
/-- Cell 2 at j = 2896: u = 7 + 2896*8 = 23175, B = 13348882, arrivals 81/268. -/
theorem cell2_arrivals :
    iter 81 13348882 = 1 ∧ iter 268 120139937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13348882 ↔ P 120139937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13348882 ≠ iter k 120139937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2896: u = 11 + 2896*16 = 46347, B = 26695954, arrivals 166/166. -/
theorem cell3_arrivals :
    iter 166 26695954 = 1 ∧ iter 166 240263585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26695954 ↔ P 240263585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 1523855. -/
theorem cell3_meet : iter 39 26695954 = iter 39 240263585 := by
  decide +kernel
/-- Cell 4 at j = 2896: u = 19 + 2896*32 = 92691, B = 53390098, arrivals 113/129. -/
theorem cell4_arrivals :
    iter 113 53390098 = 1 ∧ iter 129 480510881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53390098 ↔ P 480510881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 53390098 = iter 128 480510881 := by
  decide +kernel
/-- Cell 5 at j = 2896: u = 3 + 2896*64 = 185347, B = 106759954, arrivals 103/98. -/
theorem cell5_arrivals :
    iter 103 106759954 = 1 ∧ iter 98 960839585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106759954 ↔ P 960839585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 106759954 ≠ iter k 960839585 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2896: u = 99 + 2896*128 = 370787, B = 213573394, arrivals 272/272. -/
theorem cell6_arrivals :
    iter 272 213573394 = 1 ∧ iter 272 1922160545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213573394 ↔ P 1922160545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 60, value 1029791. -/
theorem cell6_meet : iter 60 213573394 = iter 60 1922160545 := by
  decide +kernel
/-- Cell 7 at j = 2896: u = 35 + 2896*256 = 741411, B = 427052818, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 427052818 = 1 ∧ iter 162 3843475361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427052818 ↔ P 3843475361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42753503. -/
theorem cell7_meet : iter 16 427052818 = iter 16 3843475361 := by
  decide +kernel
/-- Cell 8 at j = 2896: u = 419 + 2896*512 = 1483171, B = 854306578, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 854306578 = 1 ∧ iter 133 7688759201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854306578 ↔ P 7688759201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 64145342. -/
theorem cell8_meet : iter 18 854306578 = iter 18 7688759201 := by
  decide +kernel
/-- Cell 9 at j = 2896: u = 675 + 2896*1024 = 2966179, B = 1708519186, arrivals 134/191. -/
theorem cell9_arrivals :
    iter 134 1708519186 = 1 ∧ iter 191 15376672673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1708519186 ↔ P 15376672673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1708519186 ≠ iter k 15376672673 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2896: u = 163 + 2896*2048 = 5931171, B = 3416354578, arrivals 89/103. -/
theorem cell10_arrivals :
    iter 89 3416354578 = 1 ∧ iter 103 30747191201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3416354578 ↔ P 30747191201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 102, value 2. -/
theorem cell10_meet : iter 102 3416354578 = iter 102 30747191201 := by
  decide +kernel
/-- Cell 11 at j = 2896: u = 1187 + 2896*4096 = 11863203, B = 6833205010, arrivals 90/231. -/
theorem cell11_arrivals :
    iter 90 6833205010 = 1 ∧ iter 231 61498845089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6833205010 ↔ P 61498845089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6833205010 ≠ iter k 61498845089 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2896: u = 7331 + 2896*8192 = 23731363, B = 13669265170, arrivals 137/194. -/
theorem cell12_arrivals :
    iter 137 13669265170 = 1 ∧ iter 194 123023386529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13669265170 ↔ P 123023386529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13669265170 ≠ iter k 123023386529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2896: u = 3235 + 2896*16384 = 47451299, B = 27331948306, arrivals 176/176. -/
theorem cell13_arrivals :
    iter 176 27331948306 = 1 ∧ iter 176 245987534753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27331948306 ↔ P 245987534753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 115567202. -/
theorem cell13_meet : iter 38 27331948306 = iter 38 245987534753 := by
  decide +kernel
/-- Cell 14 at j = 2896: u = 11427 + 2896*32768 = 94907555, B = 54666751762, arrivals 123/177. -/
theorem cell14_arrivals :
    iter 123 54666751762 = 1 ∧ iter 177 492000765857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54666751762 ↔ P 492000765857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 54666751762 = iter 176 492000765857 := by
  decide +kernel
/-- Cell 16 at j = 2896: u = 27811 + 2896*131072 = 379612323, B = 218656698130, arrivals 217/263. -/
theorem cell16_arrivals :
    iter 217 218656698130 = 1 ∧ iter 263 1967910283169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218656698130 ↔ P 1967910283169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 262, value 2. -/
theorem cell16_meet : iter 262 218656698130 = iter 262 1967910283169 := by
  decide +kernel
/-- Cell 17 at j = 2896: u = 224419 + 2896*262144 = 759393443, B = 437410623250, arrivals 126/207. -/
theorem cell17_arrivals :
    iter 126 437410623250 = 1 ∧ iter 207 3936695609249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437410623250 ↔ P 3936695609249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 437410623250 ≠ iter k 3936695609249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2896: u = 93347 + 2896*524288 = 1518431395, B = 874616483602, arrivals 143/181. -/
theorem cell18_arrivals :
    iter 143 874616483602 = 1 ∧ iter 181 7871548352417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874616483602 ↔ P 7871548352417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 874616483602 = iter 180 7871548352417 := by
  decide +kernel
/-- Cell 28 at j = 2896: u = 409824419 + 2896*452984832 = 1312253897891, B = 755858245185298, arrivals 243/281. -/
theorem cell28_arrivals :
    iter 243 755858245185298 = 1 ∧ iter 281 6802724206667681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755858245185298 ↔ P 6802724206667681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 280, value 2. -/
theorem cell28_meet : iter 280 755858245185298 = iter 280 6802724206667681 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2896: [2, 5, 9, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13348882 ≠ iter k 120139937 ∧
    iter k 106759954 ≠ iter k 960839585 ∧
    iter k 1708519186 ≠ iter k 15376672673 ∧
    iter k 6833205010 ≠ iter k 61498845089 ∧
    iter k 13669265170 ≠ iter k 123023386529 ∧
    iter k 437410623250 ≠ iter k 3936695609249 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2896

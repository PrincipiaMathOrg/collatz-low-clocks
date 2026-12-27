set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1296.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1296, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1296 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1296.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1296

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










/-- Cell 0 at j = 1296: u = 0 + 1296*2 = 2592, B = 1493074, arrivals 138/157. -/
theorem cell0_arrivals :
    iter 138 1493074 = 1 ∧ iter 157 13437665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1493074 ↔ P 13437665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1493074 ≠ iter k 13437665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1296: u = 1 + 1296*4 = 5185, B = 2986642, arrivals 185/63. -/
theorem cell1_arrivals :
    iter 185 2986642 = 1 ∧ iter 63 26879777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2986642 ↔ P 26879777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 2986642 = iter 184 26879777 := by
  decide +kernel
/-- Cell 2 at j = 1296: u = 7 + 1296*8 = 10375, B = 5976082, arrivals 178/110. -/
theorem cell2_arrivals :
    iter 178 5976082 = 1 ∧ iter 110 53784737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5976082 ↔ P 53784737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 5976082 = iter 177 53784737 := by
  decide +kernel
/-- Cell 3 at j = 1296: u = 11 + 1296*16 = 20747, B = 11950354, arrivals 103/149. -/
theorem cell3_arrivals :
    iter 103 11950354 = 1 ∧ iter 149 107553185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11950354 ↔ P 107553185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 11950354 = iter 148 107553185 := by
  decide +kernel
/-- Cell 4 at j = 1296: u = 19 + 1296*32 = 41491, B = 23898898, arrivals 85/150. -/
theorem cell4_arrivals :
    iter 85 23898898 = 1 ∧ iter 150 215090081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23898898 ↔ P 215090081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23898898 ≠ iter k 215090081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1296: u = 3 + 1296*64 = 82947, B = 47777554, arrivals 143/105. -/
theorem cell5_arrivals :
    iter 143 47777554 = 1 ∧ iter 105 429997985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47777554 ↔ P 429997985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 47777554 = iter 142 429997985 := by
  decide +kernel
/-- Cell 6 at j = 1296: u = 99 + 1296*128 = 165987, B = 95608594, arrivals 182/171. -/
theorem cell6_arrivals :
    iter 182 95608594 = 1 ∧ iter 171 860477345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95608594 ↔ P 860477345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 95608594 ≠ iter k 860477345 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1296: u = 35 + 1296*256 = 331811, B = 191123218, arrivals 183/183. -/
theorem cell7_arrivals :
    iter 183 191123218 = 1 ∧ iter 183 1720108961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191123218 ↔ P 1720108961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19133903. -/
theorem cell7_meet : iter 16 191123218 = iter 16 1720108961 := by
  decide +kernel
/-- Cell 8 at j = 1296: u = 419 + 1296*512 = 663971, B = 382447378, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 382447378 = 1 ∧ iter 89 3442026401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382447378 ↔ P 3442026401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 28715942. -/
theorem cell8_meet : iter 18 382447378 = iter 18 3442026401 := by
  decide +kernel
/-- Cell 9 at j = 1296: u = 675 + 1296*1024 = 1327779, B = 764800786, arrivals 193/174. -/
theorem cell9_arrivals :
    iter 193 764800786 = 1 ∧ iter 174 6883207073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764800786 ↔ P 6883207073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 764800786 ≠ iter k 6883207073 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1296: u = 163 + 1296*2048 = 2654371, B = 1528917778, arrivals 72/118. -/
theorem cell10_arrivals :
    iter 72 1528917778 = 1 ∧ iter 118 13760260001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1528917778 ↔ P 13760260001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 117, value 2. -/
theorem cell10_meet : iter 117 1528917778 = iter 117 13760260001 := by
  decide +kernel
/-- Cell 11 at j = 1296: u = 1187 + 1296*4096 = 5309603, B = 3058331410, arrivals 195/122. -/
theorem cell11_arrivals :
    iter 195 3058331410 = 1 ∧ iter 122 27524982689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3058331410 ↔ P 27524982689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3058331410 ≠ iter k 27524982689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1296: u = 7331 + 1296*8192 = 10624163, B = 6119517970, arrivals 120/188. -/
theorem cell12_arrivals :
    iter 120 6119517970 = 1 ∧ iter 188 55075661729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6119517970 ↔ P 55075661729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 6119517970 = iter 187 55075661729 := by
  decide +kernel
/-- Cell 13 at j = 1296: u = 3235 + 1296*16384 = 21236899, B = 12232453906, arrivals 173/170. -/
theorem cell13_arrivals :
    iter 173 12232453906 = 1 ∧ iter 170 110092085153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12232453906 ↔ P 110092085153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12232453906 ≠ iter k 110092085153 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1296: u = 11427 + 1296*32768 = 42478755, B = 24467762962, arrivals 190/244. -/
theorem cell14_arrivals :
    iter 190 24467762962 = 1 ∧ iter 244 220209866657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24467762962 ↔ P 220209866657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 24467762962 = iter 243 220209866657 := by
  decide +kernel
/-- Cell 16 at j = 1296: u = 27811 + 1296*131072 = 169897123, B = 97860742930, arrivals 162/154. -/
theorem cell16_arrivals :
    iter 162 97860742930 = 1 ∧ iter 154 880746686369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97860742930 ↔ P 880746686369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 97860742930 = iter 161 880746686369 := by
  decide +kernel
/-- Cell 17 at j = 1296: u = 224419 + 1296*262144 = 339963043, B = 195818712850, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 195818712850 = 1 ∧ iter 155 1762368415649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195818712850 ↔ P 1762368415649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 58, value 46626293. -/
theorem cell17_meet : iter 58 195818712850 = iter 58 1762368415649 := by
  decide +kernel
/-- Cell 18 at j = 1296: u = 93347 + 1296*524288 = 679570595, B = 391432662802, arrivals 156/286. -/
theorem cell18_arrivals :
    iter 156 391432662802 = 1 ∧ iter 286 3522893965217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391432662802 ↔ P 3522893965217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 285, value 2. -/
theorem cell18_meet : iter 285 391432662802 = iter 285 3522893965217 := by
  decide +kernel
/-- Cell 28 at j = 1296: u = 409824419 + 1296*452984832 = 587478166691, B = 338387424014098, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 338387424014098 = 1 ∧ iter 199 3045486816126881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338387424014098 ↔ P 3045486816126881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 145, value 18992. -/
theorem cell28_meet : iter 145 338387424014098 = iter 145 3045486816126881 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1296: [0, 4, 6, 9, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1493074 ≠ iter k 13437665 ∧
    iter k 23898898 ≠ iter k 215090081 ∧
    iter k 95608594 ≠ iter k 860477345 ∧
    iter k 764800786 ≠ iter k 6883207073 ∧
    iter k 3058331410 ≠ iter k 27524982689 ∧
    iter k 12232453906 ≠ iter k 110092085153 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1296

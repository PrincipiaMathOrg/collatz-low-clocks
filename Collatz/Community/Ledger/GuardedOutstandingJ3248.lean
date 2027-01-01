set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3248.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3248, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3248 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3248.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3248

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










/-- Cell 0 at j = 3248: u = 0 + 3248*2 = 6496, B = 3741778, arrivals 68/179. -/
theorem cell0_arrivals :
    iter 68 3741778 = 1 ∧ iter 179 33676001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3741778 ↔ P 33676001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3741778 ≠ iter k 33676001 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3248: u = 1 + 3248*4 = 12993, B = 7484050, arrivals 134/107. -/
theorem cell1_arrivals :
    iter 134 7484050 = 1 ∧ iter 107 67356449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7484050 ↔ P 67356449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7484050 ≠ iter k 67356449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3248: u = 7 + 3248*8 = 25991, B = 14970898, arrivals 108/108. -/
theorem cell2_arrivals :
    iter 108 14970898 = 1 ∧ iter 108 134738081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14970898 ↔ P 134738081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 27440. -/
theorem cell2_meet : iter 82 14970898 = iter 82 134738081 := by
  decide +kernel
/-- Cell 3 at j = 3248: u = 11 + 3248*16 = 51979, B = 29939986, arrivals 93/163. -/
theorem cell3_arrivals :
    iter 93 29939986 = 1 ∧ iter 163 269459873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29939986 ↔ P 269459873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 29939986 = iter 162 269459873 := by
  decide +kernel
/-- Cell 4 at j = 3248: u = 19 + 3248*32 = 103955, B = 59878162, arrivals 156/94. -/
theorem cell4_arrivals :
    iter 156 59878162 = 1 ∧ iter 94 538903457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59878162 ↔ P 538903457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 59878162 = iter 155 538903457 := by
  decide +kernel
/-- Cell 5 at j = 3248: u = 3 + 3248*64 = 207875, B = 119736082, arrivals 73/184. -/
theorem cell5_arrivals :
    iter 73 119736082 = 1 ∧ iter 184 1077624737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119736082 ↔ P 1077624737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 119736082 ≠ iter k 1077624737 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3248: u = 99 + 3248*128 = 415843, B = 239525650, arrivals 166/139. -/
theorem cell6_arrivals :
    iter 166 239525650 = 1 ∧ iter 139 2155730849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239525650 ↔ P 2155730849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 239525650 ≠ iter k 2155730849 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3248: u = 35 + 3248*256 = 831523, B = 478957330, arrivals 232/232. -/
theorem cell7_arrivals :
    iter 232 478957330 = 1 ∧ iter 232 4310615969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478957330 ↔ P 4310615969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47949815. -/
theorem cell7_meet : iter 16 478957330 = iter 16 4310615969 := by
  decide +kernel
/-- Cell 8 at j = 3248: u = 419 + 3248*512 = 1663395, B = 958115602, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 958115602 = 1 ∧ iter 141 8623040417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958115602 ↔ P 8623040417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 71939810. -/
theorem cell8_meet : iter 18 958115602 = iter 18 8623040417 := by
  decide +kernel
/-- Cell 9 at j = 3248: u = 675 + 3248*1024 = 3326627, B = 1916137234, arrivals 161/142. -/
theorem cell9_arrivals :
    iter 161 1916137234 = 1 ∧ iter 142 17245235105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1916137234 ↔ P 17245235105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1916137234 ≠ iter k 17245235105 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3248: u = 163 + 3248*2048 = 6652067, B = 3831590674, arrivals 78/273. -/
theorem cell10_arrivals :
    iter 78 3831590674 = 1 ∧ iter 273 34484316065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3831590674 ↔ P 34484316065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3831590674 ≠ iter k 34484316065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3248: u = 1187 + 3248*4096 = 13304995, B = 7663677202, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 7663677202 = 1 ∧ iter 171 68973094817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7663677202 ↔ P 68973094817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 2025263. -/
theorem cell11_meet : iter 42 7663677202 = iter 42 68973094817 := by
  decide +kernel
/-- Cell 12 at j = 3248: u = 7331 + 3248*8192 = 26614947, B = 15330209554, arrivals 164/229. -/
theorem cell12_arrivals :
    iter 164 15330209554 = 1 ∧ iter 229 137971885985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15330209554 ↔ P 137971885985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15330209554 ≠ iter k 137971885985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3248: u = 3235 + 3248*16384 = 53218467, B = 30653837074, arrivals 119/165. -/
theorem cell13_arrivals :
    iter 119 30653837074 = 1 ∧ iter 165 275884533665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30653837074 ↔ P 275884533665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 30653837074 = iter 164 275884533665 := by
  decide +kernel
/-- Cell 14 at j = 3248: u = 11427 + 3248*32768 = 106441891, B = 61310529298, arrivals 188/212. -/
theorem cell14_arrivals :
    iter 188 61310529298 = 1 ∧ iter 212 551794763681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61310529298 ↔ P 551794763681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 61310529298 = iter 211 551794763681 := by
  decide +kernel
/-- Cell 16 at j = 3248: u = 27811 + 3248*131072 = 425749667, B = 245231808274, arrivals 279/190. -/
theorem cell16_arrivals :
    iter 279 245231808274 = 1 ∧ iter 190 2207086274465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245231808274 ↔ P 2207086274465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 245231808274 ≠ iter k 2207086274465 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3248: u = 224419 + 3248*262144 = 851668131, B = 490560843538, arrivals 177/177. -/
theorem cell17_arrivals :
    iter 177 490560843538 = 1 ∧ iter 177 4415047591841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490560843538 ↔ P 4415047591841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 46, value 24307382. -/
theorem cell17_meet : iter 46 490560843538 = iter 46 4415047591841 := by
  decide +kernel
/-- Cell 18 at j = 3248: u = 93347 + 3248*524288 = 1702980771, B = 980916924178, arrivals 246/281. -/
theorem cell18_arrivals :
    iter 246 980916924178 = 1 ∧ iter 281 8828252317601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980916924178 ↔ P 8828252317601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 980916924178 ≠ iter k 8828252317601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3248: u = 409824419 + 3248*452984832 = 1471704558755, B = 847701825842962, arrivals 305/305. -/
theorem cell28_arrivals :
    iter 305 847701825842962 = 1 ∧ iter 305 7629316432586657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847701825842962 ↔ P 7629316432586657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 1275864927032. -/
theorem cell28_meet : iter 49 847701825842962 = iter 49 7629316432586657 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3248: [0, 1, 5, 6, 9, 10, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3741778 ≠ iter k 33676001 ∧
    iter k 7484050 ≠ iter k 67356449 ∧
    iter k 119736082 ≠ iter k 1077624737 ∧
    iter k 239525650 ≠ iter k 2155730849 ∧
    iter k 1916137234 ≠ iter k 17245235105 ∧
    iter k 3831590674 ≠ iter k 34484316065 ∧
    iter k 15330209554 ≠ iter k 137971885985 ∧
    iter k 245231808274 ≠ iter k 2207086274465 ∧
    iter k 980916924178 ≠ iter k 8828252317601 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3248

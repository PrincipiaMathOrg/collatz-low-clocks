set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2261.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2261, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2261 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2261.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2261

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










/-- Cell 0 at j = 2261: u = 0 + 2261*2 = 4522, B = 2604754, arrivals 169/85. -/
theorem cell0_arrivals :
    iter 169 2604754 = 1 ∧ iter 85 23442785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2604754 ↔ P 23442785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2604754 = iter 168 23442785 := by
  decide +kernel
/-- Cell 1 at j = 2261: u = 1 + 2261*4 = 9045, B = 5210002, arrivals 51/86. -/
theorem cell1_arrivals :
    iter 51 5210002 = 1 ∧ iter 86 46890017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5210002 ↔ P 46890017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5210002 ≠ iter k 46890017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2261: u = 7 + 2261*8 = 18095, B = 10422802, arrivals 144/106. -/
theorem cell2_arrivals :
    iter 144 10422802 = 1 ∧ iter 106 93805217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10422802 ↔ P 93805217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 10422802 = iter 143 93805217 := by
  decide +kernel
/-- Cell 3 at j = 2261: u = 11 + 2261*16 = 36187, B = 20843794, arrivals 107/126. -/
theorem cell3_arrivals :
    iter 107 20843794 = 1 ∧ iter 126 187594145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20843794 ↔ P 187594145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20843794 ≠ iter k 187594145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2261: u = 19 + 2261*32 = 72371, B = 41685778, arrivals 89/173. -/
theorem cell4_arrivals :
    iter 89 41685778 = 1 ∧ iter 173 375172001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41685778 ↔ P 375172001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 172, value 2. -/
theorem cell4_meet : iter 172 41685778 = iter 172 375172001 := by
  decide +kernel
/-- Cell 5 at j = 2261: u = 3 + 2261*64 = 144707, B = 83351314, arrivals 90/174. -/
theorem cell5_arrivals :
    iter 90 83351314 = 1 ∧ iter 174 750161825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83351314 ↔ P 750161825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 173, value 2. -/
theorem cell5_meet : iter 173 83351314 = iter 173 750161825 := by
  decide +kernel
/-- Cell 6 at j = 2261: u = 99 + 2261*128 = 289507, B = 166756114, arrivals 232/110. -/
theorem cell6_arrivals :
    iter 232 166756114 = 1 ∧ iter 110 1500805025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166756114 ↔ P 1500805025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 231, value 2. -/
theorem cell6_meet : iter 231 166756114 = iter 231 1500805025 := by
  decide +kernel
/-- Cell 7 at j = 2261: u = 35 + 2261*256 = 578851, B = 333418258, arrivals 168/149. -/
theorem cell7_arrivals :
    iter 168 333418258 = 1 ∧ iter 149 3000764321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333418258 ↔ P 3000764321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 333418258 ≠ iter k 3000764321 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2261: u = 419 + 2261*512 = 1158051, B = 667037458, arrivals 234/234. -/
theorem cell8_arrivals :
    iter 234 667037458 = 1 ∧ iter 234 6003337121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667037458 ↔ P 6003337121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 2228483. -/
theorem cell8_meet : iter 32 667037458 = iter 32 6003337121 := by
  decide +kernel
/-- Cell 9 at j = 2261: u = 675 + 2261*1024 = 2315939, B = 1333980946, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 1333980946 = 1 ∧ iter 94 12005828513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1333980946 ↔ P 12005828513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 28170434. -/
theorem cell9_meet : iter 23 1333980946 = iter 23 12005828513 := by
  decide +kernel
/-- Cell 10 at j = 2261: u = 163 + 2261*2048 = 4630691, B = 2667278098, arrivals 160/179. -/
theorem cell10_arrivals :
    iter 160 2667278098 = 1 ∧ iter 179 24005502881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2667278098 ↔ P 24005502881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2667278098 ≠ iter k 24005502881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2261: u = 1187 + 2261*4096 = 9262243, B = 5335052050, arrivals 283/96. -/
theorem cell11_arrivals :
    iter 283 5335052050 = 1 ∧ iter 96 48015468449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5335052050 ↔ P 48015468449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5335052050 ≠ iter k 48015468449 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2261: u = 7331 + 2261*8192 = 18529443, B = 10672959250, arrivals 238/211. -/
theorem cell12_arrivals :
    iter 238 10672959250 = 1 ∧ iter 211 96056633249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10672959250 ↔ P 96056633249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10672959250 ≠ iter k 96056633249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2261: u = 3235 + 2261*16384 = 37047459, B = 21339336466, arrivals 117/231. -/
theorem cell13_arrivals :
    iter 117 21339336466 = 1 ∧ iter 231 192054028193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21339336466 ↔ P 192054028193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 230, value 2. -/
theorem cell13_meet : iter 230 21339336466 = iter 230 192054028193 := by
  decide +kernel
/-- Cell 14 at j = 2261: u = 11427 + 2261*32768 = 74099875, B = 42681528082, arrivals 118/118. -/
theorem cell14_arrivals :
    iter 118 42681528082 = 1 ∧ iter 118 384133752737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42681528082 ↔ P 384133752737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 57101699. -/
theorem cell14_meet : iter 46 42681528082 = iter 46 384133752737 := by
  decide +kernel
/-- Cell 16 at j = 2261: u = 27811 + 2261*131072 = 296381603, B = 170715803410, arrivals 139/150. -/
theorem cell16_arrivals :
    iter 139 170715803410 = 1 ∧ iter 150 1536442230689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170715803410 ↔ P 1536442230689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 170715803410 ≠ iter k 1536442230689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2261: u = 224419 + 2261*262144 = 592932003, B = 341528833810, arrivals 186/167. -/
theorem cell17_arrivals :
    iter 186 341528833810 = 1 ∧ iter 167 3073759504289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341528833810 ↔ P 3073759504289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 341528833810 ≠ iter k 3073759504289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2261: u = 93347 + 2261*524288 = 1185508515, B = 682852904722, arrivals 179/244. -/
theorem cell18_arrivals :
    iter 179 682852904722 = 1 ∧ iter 244 6145676142497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682852904722 ↔ P 6145676142497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 682852904722 ≠ iter k 6145676142497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2261: u = 409824419 + 2261*452984832 = 1024608529571, B = 590174513032978, arrivals 238/211. -/
theorem cell28_arrivals :
    iter 238 590174513032978 = 1 ∧ iter 211 5311570617296801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590174513032978 ↔ P 5311570617296801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 590174513032978 ≠ iter k 5311570617296801 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2261: [1, 3, 7, 10, 11, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5210002 ≠ iter k 46890017 ∧
    iter k 20843794 ≠ iter k 187594145 ∧
    iter k 333418258 ≠ iter k 3000764321 ∧
    iter k 2667278098 ≠ iter k 24005502881 ∧
    iter k 5335052050 ≠ iter k 48015468449 ∧
    iter k 10672959250 ≠ iter k 96056633249 ∧
    iter k 170715803410 ≠ iter k 1536442230689 ∧
    iter k 341528833810 ≠ iter k 3073759504289 ∧
    iter k 682852904722 ≠ iter k 6145676142497 ∧
    iter k 590174513032978 ≠ iter k 5311570617296801 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2261

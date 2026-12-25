set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1002.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1002, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1002 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1002.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1002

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










/-- Cell 0 at j = 1002: u = 0 + 1002*2 = 2004, B = 1154386, arrivals 144/136. -/
theorem cell0_arrivals :
    iter 144 1154386 = 1 ∧ iter 136 10389473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154386 ↔ P 10389473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 1154386 = iter 143 10389473 := by
  decide +kernel
/-- Cell 1 at j = 1002: u = 1 + 1002*4 = 4009, B = 2309266, arrivals 61/210. -/
theorem cell1_arrivals :
    iter 61 2309266 = 1 ∧ iter 210 20783393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2309266 ↔ P 20783393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2309266 ≠ iter k 20783393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1002: u = 7 + 1002*8 = 8023, B = 4621330, arrivals 108/70. -/
theorem cell2_arrivals :
    iter 108 4621330 = 1 ∧ iter 70 41591969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4621330 ↔ P 41591969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 4621330 = iter 107 41591969 := by
  decide +kernel
/-- Cell 3 at j = 1002: u = 11 + 1002*16 = 16043, B = 9240850, arrivals 109/74. -/
theorem cell3_arrivals :
    iter 109 9240850 = 1 ∧ iter 74 83167649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9240850 ↔ P 83167649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9240850 ≠ iter k 83167649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1002: u = 19 + 1002*32 = 32083, B = 18479890, arrivals 56/124. -/
theorem cell4_arrivals :
    iter 56 18479890 = 1 ∧ iter 124 166319009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18479890 ↔ P 166319009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 18479890 = iter 123 166319009 := by
  decide +kernel
/-- Cell 5 at j = 1002: u = 3 + 1002*64 = 64131, B = 36939538, arrivals 92/122. -/
theorem cell5_arrivals :
    iter 92 36939538 = 1 ∧ iter 122 332455841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36939538 ↔ P 332455841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 121, value 2. -/
theorem cell5_meet : iter 121 36939538 = iter 121 332455841 := by
  decide +kernel
/-- Cell 6 at j = 1002: u = 99 + 1002*128 = 128355, B = 73932562, arrivals 112/150. -/
theorem cell6_arrivals :
    iter 112 73932562 = 1 ∧ iter 150 665393057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73932562 ↔ P 665393057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 73932562 = iter 149 665393057 := by
  decide +kernel
/-- Cell 7 at j = 1002: u = 35 + 1002*256 = 256547, B = 147771154, arrivals 216/132. -/
theorem cell7_arrivals :
    iter 216 147771154 = 1 ∧ iter 132 1329940385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147771154 ↔ P 1329940385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 215, value 2. -/
theorem cell7_meet : iter 215 147771154 = iter 215 1329940385 := by
  decide +kernel
/-- Cell 8 at j = 1002: u = 419 + 1002*512 = 513443, B = 295743250, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 295743250 = 1 ∧ iter 160 2661689249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295743250 ↔ P 2661689249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 74944541. -/
theorem cell8_meet : iter 21 295743250 = iter 21 2661689249 := by
  decide +kernel
/-- Cell 9 at j = 1002: u = 675 + 1002*1024 = 1026723, B = 591392530, arrivals 129/153. -/
theorem cell9_arrivals :
    iter 129 591392530 = 1 ∧ iter 153 5322532769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591392530 ↔ P 5322532769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 591392530 = iter 152 5322532769 := by
  decide +kernel
/-- Cell 10 at j = 1002: u = 163 + 1002*2048 = 2052259, B = 1182101266, arrivals 219/219. -/
theorem cell10_arrivals :
    iter 219 1182101266 = 1 ∧ iter 219 10638911393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182101266 ↔ P 10638911393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 3098. -/
theorem cell10_meet : iter 139 1182101266 = iter 139 10638911393 := by
  decide +kernel
/-- Cell 11 at j = 1002: u = 1187 + 1002*4096 = 4105379, B = 2364698386, arrivals 201/201. -/
theorem cell11_arrivals :
    iter 201 2364698386 = 1 ∧ iter 201 21282285473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2364698386 ↔ P 21282285473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 89987519. -/
theorem cell11_meet : iter 38 2364698386 = iter 38 21282285473 := by
  decide +kernel
/-- Cell 12 at j = 1002: u = 7331 + 1002*8192 = 8215715, B = 4732251922, arrivals 118/186. -/
theorem cell12_arrivals :
    iter 118 4732251922 = 1 ∧ iter 186 42590267297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4732251922 ↔ P 42590267297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 4732251922 = iter 185 42590267297 := by
  decide +kernel
/-- Cell 13 at j = 1002: u = 3235 + 1002*16384 = 16420003, B = 9457921810, arrivals 92/119. -/
theorem cell13_arrivals :
    iter 92 9457921810 = 1 ∧ iter 119 85121296289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9457921810 ↔ P 85121296289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9457921810 ≠ iter k 85121296289 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1002: u = 11427 + 1002*32768 = 32844963, B = 18918698770, arrivals 85/120. -/
theorem cell14_arrivals :
    iter 85 18918698770 = 1 ∧ iter 120 170268288929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18918698770 ↔ P 170268288929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18918698770 ≠ iter k 170268288929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1002: u = 27811 + 1002*131072 = 131361955, B = 75664486162, arrivals 152/122. -/
theorem cell16_arrivals :
    iter 152 75664486162 = 1 ∧ iter 122 680980375457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75664486162 ↔ P 680980375457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 151, value 2. -/
theorem cell16_meet : iter 151 75664486162 = iter 151 680980375457 := by
  decide +kernel
/-- Cell 17 at j = 1002: u = 224419 + 1002*262144 = 262892707, B = 151426199314, arrivals 104/264. -/
theorem cell17_arrivals :
    iter 104 151426199314 = 1 ∧ iter 264 1362835793825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151426199314 ↔ P 1362835793825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 263, value 2. -/
theorem cell17_meet : iter 263 151426199314 = iter 263 1362835793825 := by
  decide +kernel
/-- Cell 18 at j = 1002: u = 93347 + 1002*524288 = 525429923, B = 302647635730, arrivals 138/254. -/
theorem cell18_arrivals :
    iter 138 302647635730 = 1 ∧ iter 254 2723828721569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302647635730 ↔ P 2723828721569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 253, value 2. -/
theorem cell18_meet : iter 253 302647635730 = iter 253 2723828721569 := by
  decide +kernel
/-- Cell 28 at j = 1002: u = 409824419 + 1002*452984832 = 454300626083, B = 261677160623890, arrivals 278/240. -/
theorem cell28_arrivals :
    iter 278 261677160623890 = 1 ∧ iter 240 2355094445615009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261677160623890 ↔ P 2355094445615009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 277, value 2. -/
theorem cell28_meet : iter 277 261677160623890 = iter 277 2355094445615009 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1002: [1, 3, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2309266 ≠ iter k 20783393 ∧
    iter k 9240850 ≠ iter k 83167649 ∧
    iter k 9457921810 ≠ iter k 85121296289 ∧
    iter k 18918698770 ≠ iter k 170268288929 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1002

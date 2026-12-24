set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2112.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2112, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2112 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2112.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2112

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










/-- Cell 0 at j = 2112: u = 0 + 2112*2 = 4224, B = 2433106, arrivals 129/153. -/
theorem cell0_arrivals :
    iter 129 2433106 = 1 ∧ iter 153 21897953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2433106 ↔ P 21897953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 2. -/
theorem cell0_meet : iter 152 2433106 = iter 152 21897953 := by
  decide +kernel
/-- Cell 1 at j = 2112: u = 1 + 2112*4 = 8449, B = 4866706, arrivals 116/97. -/
theorem cell1_arrivals :
    iter 116 4866706 = 1 ∧ iter 97 43800353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4866706 ↔ P 43800353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4866706 ≠ iter k 43800353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2112: u = 7 + 2112*8 = 16903, B = 9736210, arrivals 109/117. -/
theorem cell2_arrivals :
    iter 109 9736210 = 1 ∧ iter 117 87625889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9736210 ↔ P 87625889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 116, value 2. -/
theorem cell2_meet : iter 116 9736210 = iter 116 87625889 := by
  decide +kernel
/-- Cell 3 at j = 2112: u = 11 + 2112*16 = 33803, B = 19470610, arrivals 118/83. -/
theorem cell3_arrivals :
    iter 118 19470610 = 1 ∧ iter 83 175235489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19470610 ↔ P 175235489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19470610 ≠ iter k 175235489 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2112: u = 19 + 2112*32 = 67603, B = 38939410, arrivals 84/84. -/
theorem cell4_arrivals :
    iter 84 38939410 = 1 ∧ iter 84 350454689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38939410 ↔ P 350454689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 30872. -/
theorem cell4_meet : iter 42 38939410 = iter 42 350454689 := by
  decide +kernel
/-- Cell 5 at j = 2112: u = 3 + 2112*64 = 135171, B = 77858578, arrivals 85/85. -/
theorem cell5_arrivals :
    iter 85 77858578 = 1 ∧ iter 85 700727201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77858578 ↔ P 700727201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 8768981. -/
theorem cell5_meet : iter 19 77858578 = iter 19 700727201 := by
  decide +kernel
/-- Cell 6 at j = 2112: u = 99 + 2112*128 = 270435, B = 155770642, arrivals 121/121. -/
theorem cell6_arrivals :
    iter 121 155770642 = 1 ∧ iter 121 1401935777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155770642 ↔ P 1401935777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 219548. -/
theorem cell6_meet : iter 38 155770642 = iter 38 1401935777 := by
  decide +kernel
/-- Cell 7 at j = 2112: u = 35 + 2112*256 = 540707, B = 311447314, arrivals 225/225. -/
theorem cell7_arrivals :
    iter 225 311447314 = 1 ∧ iter 225 2803025825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311447314 ↔ P 2803025825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31179899. -/
theorem cell7_meet : iter 16 311447314 = iter 16 2803025825 := by
  decide +kernel
/-- Cell 8 at j = 2112: u = 419 + 2112*512 = 1081763, B = 623095570, arrivals 69/69. -/
theorem cell8_arrivals :
    iter 69 623095570 = 1 ∧ iter 69 5607860129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623095570 ↔ P 5607860129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 46784936. -/
theorem cell8_meet : iter 18 623095570 = iter 18 5607860129 := by
  decide +kernel
/-- Cell 9 at j = 2112: u = 675 + 2112*1024 = 2163363, B = 1246097170, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 1246097170 = 1 ∧ iter 124 11214874529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1246097170 ↔ P 11214874529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 63, value 83450. -/
theorem cell9_meet : iter 63 1246097170 = iter 63 11214874529 := by
  decide +kernel
/-- Cell 10 at j = 2112: u = 163 + 2112*2048 = 4325539, B = 2491510546, arrivals 90/228. -/
theorem cell10_arrivals :
    iter 90 2491510546 = 1 ∧ iter 228 22423594913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2491510546 ↔ P 22423594913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 227, value 2. -/
theorem cell10_meet : iter 227 2491510546 = iter 227 22423594913 := by
  decide +kernel
/-- Cell 11 at j = 2112: u = 1187 + 2112*4096 = 8651939, B = 4983516946, arrivals 191/156. -/
theorem cell11_arrivals :
    iter 191 4983516946 = 1 ∧ iter 156 44851652513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4983516946 ↔ P 44851652513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4983516946 ≠ iter k 44851652513 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2112: u = 7331 + 2112*8192 = 17308835, B = 9969889042, arrivals 276/230. -/
theorem cell12_arrivals :
    iter 276 9969889042 = 1 ∧ iter 230 89729001377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9969889042 ↔ P 89729001377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 275, value 2. -/
theorem cell12_meet : iter 275 9969889042 = iter 275 89729001377 := by
  decide +kernel
/-- Cell 13 at j = 2112: u = 3235 + 2112*16384 = 34606243, B = 19933196050, arrivals 158/158. -/
theorem cell13_arrivals :
    iter 158 19933196050 = 1 ∧ iter 158 179398764449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19933196050 ↔ P 179398764449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 88, value 21143. -/
theorem cell13_meet : iter 88 19933196050 = iter 88 179398764449 := by
  decide +kernel
/-- Cell 14 at j = 2112: u = 11427 + 2112*32768 = 69217443, B = 39869247250, arrivals 167/129. -/
theorem cell14_arrivals :
    iter 167 39869247250 = 1 ∧ iter 129 358823225249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39869247250 ↔ P 358823225249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 166, value 2. -/
theorem cell14_meet : iter 166 39869247250 = iter 166 358823225249 := by
  decide +kernel
/-- Cell 16 at j = 2112: u = 27811 + 2112*131072 = 276851875, B = 159466680082, arrivals 234/234. -/
theorem cell16_arrivals :
    iter 234 159466680082 = 1 ∧ iter 234 1435200120737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159466680082 ↔ P 1435200120737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 134, value 6113. -/
theorem cell16_meet : iter 134 159466680082 = iter 134 1435200120737 := by
  decide +kernel
/-- Cell 17 at j = 2112: u = 224419 + 2112*262144 = 553872547, B = 319030587154, arrivals 113/170. -/
theorem cell17_arrivals :
    iter 113 319030587154 = 1 ∧ iter 170 2871275284385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319030587154 ↔ P 2871275284385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 319030587154 ≠ iter k 2871275284385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2112: u = 93347 + 2112*524288 = 1107389603, B = 637856411410, arrivals 147/152. -/
theorem cell18_arrivals :
    iter 147 637856411410 = 1 ∧ iter 152 5740707702689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637856411410 ↔ P 5740707702689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 637856411410 ≠ iter k 5740707702689 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2112: u = 409824419 + 2112*452984832 = 957113789603, B = 551297542811410, arrivals 241/241. -/
theorem cell28_arrivals :
    iter 241 551297542811410 = 1 ∧ iter 241 4961677885302689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551297542811410 ↔ P 4961677885302689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 61463016200. -/
theorem cell28_meet : iter 48 551297542811410 = iter 48 4961677885302689 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2112: [1, 3, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4866706 ≠ iter k 43800353 ∧
    iter k 19470610 ≠ iter k 175235489 ∧
    iter k 4983516946 ≠ iter k 44851652513 ∧
    iter k 319030587154 ≠ iter k 2871275284385 ∧
    iter k 637856411410 ≠ iter k 5740707702689 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2112

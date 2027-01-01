set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4192.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4192, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4192 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4192.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4192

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










/-- Cell 0 at j = 4192: u = 0 + 4192*2 = 8384, B = 4829266, arrivals 154/135. -/
theorem cell0_arrivals :
    iter 154 4829266 = 1 ∧ iter 135 43463393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4829266 ↔ P 43463393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4829266 ≠ iter k 43463393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4192: u = 1 + 4192*4 = 16769, B = 9659026, arrivals 174/98. -/
theorem cell1_arrivals :
    iter 174 9659026 = 1 ∧ iter 98 86931233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9659026 ↔ P 86931233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 173, value 2. -/
theorem cell1_meet : iter 173 9659026 = iter 173 86931233 := by
  decide +kernel
/-- Cell 2 at j = 4192: u = 7 + 4192*8 = 33543, B = 19320850, arrivals 91/137. -/
theorem cell2_arrivals :
    iter 91 19320850 = 1 ∧ iter 137 173887649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19320850 ↔ P 173887649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 19320850 = iter 136 173887649 := by
  decide +kernel
/-- Cell 3 at j = 4192: u = 11 + 4192*16 = 67083, B = 38639890, arrivals 100/138. -/
theorem cell3_arrivals :
    iter 100 38639890 = 1 ∧ iter 138 347759009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38639890 ↔ P 347759009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 38639890 = iter 137 347759009 := by
  decide +kernel
/-- Cell 4 at j = 4192: u = 19 + 4192*32 = 134163, B = 77277970, arrivals 85/158. -/
theorem cell4_arrivals :
    iter 85 77277970 = 1 ∧ iter 158 695501729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77277970 ↔ P 695501729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 77277970 ≠ iter k 695501729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4192: u = 3 + 4192*64 = 268291, B = 154535698, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 154535698 = 1 ∧ iter 140 1390821281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154535698 ↔ P 1390821281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 26107346. -/
theorem cell5_meet : iter 20 154535698 = iter 20 1390821281 := by
  decide +kernel
/-- Cell 6 at j = 4192: u = 99 + 4192*128 = 536675, B = 309124882, arrivals 106/152. -/
theorem cell6_arrivals :
    iter 106 309124882 = 1 ∧ iter 152 2782123937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309124882 ↔ P 2782123937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 309124882 = iter 151 2782123937 := by
  decide +kernel
/-- Cell 7 at j = 4192: u = 35 + 4192*256 = 1073187, B = 618155794, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 618155794 = 1 ∧ iter 199 5563402145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618155794 ↔ P 5563402145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61885379. -/
theorem cell7_meet : iter 16 618155794 = iter 16 5563402145 := by
  decide +kernel
/-- Cell 8 at j = 4192: u = 419 + 4192*512 = 2146723, B = 1236512530, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 1236512530 = 1 ∧ iter 105 11128612769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236512530 ↔ P 11128612769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 92843156. -/
theorem cell8_meet : iter 18 1236512530 = iter 18 11128612769 := by
  decide +kernel
/-- Cell 9 at j = 4192: u = 675 + 4192*1024 = 4293283, B = 2472931090, arrivals 90/163. -/
theorem cell9_arrivals :
    iter 90 2472931090 = 1 ∧ iter 163 22256379809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2472931090 ↔ P 22256379809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2472931090 ≠ iter k 22256379809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4192: u = 163 + 4192*2048 = 8585379, B = 4945178386, arrivals 164/145. -/
theorem cell10_arrivals :
    iter 164 4945178386 = 1 ∧ iter 145 44506605473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4945178386 ↔ P 44506605473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4945178386 ≠ iter k 44506605473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4192: u = 1187 + 4192*4096 = 17171619, B = 9890852626, arrivals 165/146. -/
theorem cell11_arrivals :
    iter 165 9890852626 = 1 ∧ iter 146 89017673633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9890852626 ↔ P 89017673633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9890852626 ≠ iter k 89017673633 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4192: u = 7331 + 4192*8192 = 34348195, B = 19784560402, arrivals 101/147. -/
theorem cell12_arrivals :
    iter 101 19784560402 = 1 ∧ iter 147 178061043617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19784560402 ↔ P 178061043617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 146, value 2. -/
theorem cell12_meet : iter 146 19784560402 = iter 146 178061043617 := by
  decide +kernel
/-- Cell 13 at j = 4192: u = 3235 + 4192*16384 = 68684963, B = 39562538770, arrivals 167/224. -/
theorem cell13_arrivals :
    iter 167 39562538770 = 1 ∧ iter 224 356062848929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39562538770 ↔ P 356062848929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39562538770 ≠ iter k 356062848929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4192: u = 11427 + 4192*32768 = 137374883, B = 79127932690, arrivals 114/160. -/
theorem cell14_arrivals :
    iter 114 79127932690 = 1 ∧ iter 160 712151394209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79127932690 ↔ P 712151394209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 159, value 2. -/
theorem cell14_meet : iter 159 79127932690 = iter 159 712151394209 := by
  decide +kernel
/-- Cell 16 at j = 4192: u = 27811 + 4192*131072 = 549481635, B = 316501421842, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 316501421842 = 1 ∧ iter 162 2848512796577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316501421842 ↔ P 2848512796577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 81, value 530489. -/
theorem cell16_meet : iter 81 316501421842 = iter 81 2848512796577 := by
  decide +kernel
/-- Cell 17 at j = 4192: u = 224419 + 4192*262144 = 1099132067, B = 633100070674, arrivals 114/152. -/
theorem cell17_arrivals :
    iter 114 633100070674 = 1 ∧ iter 152 5697900636065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633100070674 ↔ P 5697900636065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 151, value 2. -/
theorem cell17_meet : iter 151 633100070674 = iter 151 5697900636065 := by
  decide +kernel
/-- Cell 18 at j = 4192: u = 93347 + 4192*524288 = 2197908643, B = 1265995378450, arrivals 153/153. -/
theorem cell18_arrivals :
    iter 153 1265995378450 = 1 ∧ iter 153 11393958406049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1265995378450 ↔ P 11393958406049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 100, value 238988. -/
theorem cell18_meet : iter 100 1265995378450 = iter 100 11393958406049 := by
  decide +kernel
/-- Cell 28 at j = 4192: u = 409824419 + 4192*452984832 = 1899322240163, B = 1094009610333970, arrivals 280/280. -/
theorem cell28_arrivals :
    iter 280 1094009610333970 = 1 ∧ iter 280 9846086493005729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094009610333970 ↔ P 9846086493005729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 231550249340. -/
theorem cell28_meet : iter 55 1094009610333970 = iter 55 9846086493005729 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4192: [0, 4, 9, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4829266 ≠ iter k 43463393 ∧
    iter k 77277970 ≠ iter k 695501729 ∧
    iter k 2472931090 ≠ iter k 22256379809 ∧
    iter k 4945178386 ≠ iter k 44506605473 ∧
    iter k 9890852626 ≠ iter k 89017673633 ∧
    iter k 39562538770 ≠ iter k 356062848929 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ4192

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2145.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2145, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2145 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2145.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2145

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










/-- Cell 0 at j = 2145: u = 0 + 2145*2 = 4290, B = 2471122, arrivals 80/80. -/
theorem cell0_arrivals :
    iter 80 2471122 = 1 ∧ iter 80 22240097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2471122 ↔ P 22240097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 52, value 37658. -/
theorem cell0_meet : iter 52 2471122 = iter 52 22240097 := by
  decide +kernel
/-- Cell 1 at j = 2145: u = 1 + 2145*4 = 8581, B = 4942738, arrivals 108/127. -/
theorem cell1_arrivals :
    iter 108 4942738 = 1 ∧ iter 127 44484641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4942738 ↔ P 44484641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4942738 ≠ iter k 44484641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2145: u = 7 + 2145*8 = 17167, B = 9888274, arrivals 98/82. -/
theorem cell2_arrivals :
    iter 98 9888274 = 1 ∧ iter 82 88994465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9888274 ↔ P 88994465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 9888274 = iter 97 88994465 := by
  decide +kernel
/-- Cell 3 at j = 2145: u = 11 + 2145*16 = 34331, B = 19774738, arrivals 156/145. -/
theorem cell3_arrivals :
    iter 156 19774738 = 1 ∧ iter 145 177972641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19774738 ↔ P 177972641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19774738 ≠ iter k 177972641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2145: u = 19 + 2145*32 = 68659, B = 39547666, arrivals 100/84. -/
theorem cell4_arrivals :
    iter 100 39547666 = 1 ∧ iter 84 355928993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39547666 ↔ P 355928993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 2. -/
theorem cell4_meet : iter 99 39547666 = iter 99 355928993 := by
  decide +kernel
/-- Cell 5 at j = 2145: u = 3 + 2145*64 = 137283, B = 79075090, arrivals 158/85. -/
theorem cell5_arrivals :
    iter 158 79075090 = 1 ∧ iter 85 711675809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79075090 ↔ P 711675809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 79075090 ≠ iter k 711675809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2145: u = 99 + 2145*128 = 274659, B = 158203666, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 158203666 = 1 ∧ iter 102 1423832993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158203666 ↔ P 1423832993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 92, value 11. -/
theorem cell6_meet : iter 92 158203666 = iter 92 1423832993 := by
  decide +kernel
/-- Cell 7 at j = 2145: u = 35 + 2145*256 = 549155, B = 316313362, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 316313362 = 1 ∧ iter 160 2846820257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316313362 ↔ P 2846820257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 47500580. -/
theorem cell7_meet : iter 17 316313362 = iter 17 2846820257 := by
  decide +kernel
/-- Cell 8 at j = 2145: u = 419 + 2145*512 = 1098659, B = 632827666, arrivals 226/226. -/
theorem cell8_arrivals :
    iter 226 632827666 = 1 ∧ iter 226 5695448993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632827666 ↔ P 5695448993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 67, value 5792735. -/
theorem cell8_meet : iter 67 632827666 = iter 67 5695448993 := by
  decide +kernel
/-- Cell 9 at j = 2145: u = 675 + 2145*1024 = 2197155, B = 1265561362, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1265561362 = 1 ∧ iter 135 11390052257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1265561362 ↔ P 11390052257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 80176736. -/
theorem cell9_meet : iter 23 1265561362 = iter 23 11390052257 := by
  decide +kernel
/-- Cell 10 at j = 2145: u = 163 + 2145*2048 = 4393123, B = 2530438930, arrivals 106/90. -/
theorem cell10_arrivals :
    iter 106 2530438930 = 1 ∧ iter 90 22773950369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2530438930 ↔ P 22773950369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 105, value 2. -/
theorem cell10_meet : iter 105 2530438930 = iter 105 22773950369 := by
  decide +kernel
/-- Cell 11 at j = 2145: u = 1187 + 2145*4096 = 8787107, B = 5061373714, arrivals 137/221. -/
theorem cell11_arrivals :
    iter 137 5061373714 = 1 ∧ iter 221 45552363425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5061373714 ↔ P 45552363425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 220, value 2. -/
theorem cell11_meet : iter 220 5061373714 = iter 220 45552363425 := by
  decide +kernel
/-- Cell 12 at j = 2145: u = 7331 + 2145*8192 = 17579171, B = 10125602578, arrivals 108/192. -/
theorem cell12_arrivals :
    iter 108 10125602578 = 1 ∧ iter 192 91130423201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10125602578 ↔ P 91130423201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 10125602578 = iter 191 91130423201 := by
  decide +kernel
/-- Cell 13 at j = 2145: u = 3235 + 2145*16384 = 35146915, B = 20244623122, arrivals 223/223. -/
theorem cell13_arrivals :
    iter 223 20244623122 = 1 ∧ iter 223 182201608097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20244623122 ↔ P 182201608097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 50725919. -/
theorem cell13_meet : iter 34 20244623122 = iter 34 182201608097 := by
  decide +kernel
/-- Cell 14 at j = 2145: u = 11427 + 2145*32768 = 70298787, B = 40492101394, arrivals 156/148. -/
theorem cell14_arrivals :
    iter 156 40492101394 = 1 ∧ iter 148 364428912545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40492101394 ↔ P 364428912545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 40492101394 = iter 155 364428912545 := by
  decide +kernel
/-- Cell 16 at j = 2145: u = 27811 + 2145*131072 = 281177251, B = 161958096658, arrivals 96/207. -/
theorem cell16_arrivals :
    iter 96 161958096658 = 1 ∧ iter 207 1457622869921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161958096658 ↔ P 1457622869921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 161958096658 ≠ iter k 1457622869921 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2145: u = 224419 + 2145*262144 = 562523299, B = 324013420306, arrivals 216/151. -/
theorem cell17_arrivals :
    iter 216 324013420306 = 1 ∧ iter 151 2916120782753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324013420306 ↔ P 2916120782753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 324013420306 ≠ iter k 2916120782753 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2145: u = 93347 + 2145*524288 = 1124691107, B = 647822077714, arrivals 228/301. -/
theorem cell18_arrivals :
    iter 228 647822077714 = 1 ∧ iter 301 5830398699425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647822077714 ↔ P 5830398699425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 647822077714 ≠ iter k 5830398699425 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2145: u = 409824419 + 2145*452984832 = 972062289059, B = 559907878498066, arrivals 241/203. -/
theorem cell28_arrivals :
    iter 241 559907878498066 = 1 ∧ iter 203 5039170906482593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559907878498066 ↔ P 5039170906482593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 240, value 2. -/
theorem cell28_meet : iter 240 559907878498066 = iter 240 5039170906482593 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2145: [1, 3, 5, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4942738 ≠ iter k 44484641 ∧
    iter k 19774738 ≠ iter k 177972641 ∧
    iter k 79075090 ≠ iter k 711675809 ∧
    iter k 161958096658 ≠ iter k 1457622869921 ∧
    iter k 324013420306 ≠ iter k 2916120782753 ∧
    iter k 647822077714 ≠ iter k 5830398699425 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2145

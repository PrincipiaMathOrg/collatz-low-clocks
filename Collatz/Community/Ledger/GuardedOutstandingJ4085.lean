set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4085.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4085, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4085 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4085.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4085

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










/-- Cell 0 at j = 4085: u = 0 + 4085*2 = 8170, B = 4706002, arrivals 89/127. -/
theorem cell0_arrivals :
    iter 89 4706002 = 1 ∧ iter 127 42354017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4706002 ↔ P 42354017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4706002 = iter 126 42354017 := by
  decide +kernel
/-- Cell 1 at j = 4085: u = 1 + 4085*4 = 16341, B = 9412498, arrivals 128/120. -/
theorem cell1_arrivals :
    iter 128 9412498 = 1 ∧ iter 120 84712481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9412498 ↔ P 84712481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9412498 = iter 127 84712481 := by
  decide +kernel
/-- Cell 2 at j = 4085: u = 7 + 4085*8 = 32687, B = 18827794, arrivals 91/91. -/
theorem cell2_arrivals :
    iter 91 18827794 = 1 ∧ iter 91 169450145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18827794 ↔ P 169450145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 63, value 1262. -/
theorem cell2_meet : iter 63 18827794 = iter 63 169450145 := by
  decide +kernel
/-- Cell 3 at j = 4085: u = 11 + 4085*16 = 65371, B = 37653778, arrivals 195/92. -/
theorem cell3_arrivals :
    iter 195 37653778 = 1 ∧ iter 92 338884001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37653778 ↔ P 338884001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37653778 ≠ iter k 338884001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4085: u = 19 + 4085*32 = 130739, B = 75305746, arrivals 93/177. -/
theorem cell4_arrivals :
    iter 93 75305746 = 1 ∧ iter 177 677751713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75305746 ↔ P 677751713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 75305746 = iter 176 677751713 := by
  decide +kernel
/-- Cell 5 at j = 4085: u = 3 + 4085*64 = 261443, B = 150591250, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 150591250 = 1 ∧ iter 94 1355321249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150591250 ↔ P 1355321249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 55, value 1181. -/
theorem cell5_meet : iter 55 150591250 = iter 55 1355321249 := by
  decide +kernel
/-- Cell 6 at j = 4085: u = 99 + 4085*128 = 522979, B = 301235986, arrivals 206/206. -/
theorem cell6_arrivals :
    iter 206 301235986 = 1 ∧ iter 206 2711123873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301235986 ↔ P 2711123873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 10734815. -/
theorem cell6_meet : iter 27 301235986 = iter 27 2711123873 := by
  decide +kernel
/-- Cell 7 at j = 4085: u = 35 + 4085*256 = 1045795, B = 602378002, arrivals 126/96. -/
theorem cell7_arrivals :
    iter 126 602378002 = 1 ∧ iter 96 5421402017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602378002 ↔ P 5421402017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 125, value 2. -/
theorem cell7_meet : iter 125 602378002 = iter 125 5421402017 := by
  decide +kernel
/-- Cell 8 at j = 4085: u = 419 + 4085*512 = 2091939, B = 1204956946, arrivals 238/238. -/
theorem cell8_arrivals :
    iter 238 1204956946 = 1 ∧ iter 238 10844612513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1204956946 ↔ P 10844612513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 76337282. -/
theorem cell8_meet : iter 23 1204956946 = iter 23 10844612513 := by
  decide +kernel
/-- Cell 9 at j = 4085: u = 675 + 4085*1024 = 4183715, B = 2409819922, arrivals 174/174. -/
theorem cell9_arrivals :
    iter 174 2409819922 = 1 ∧ iter 174 21688379297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2409819922 ↔ P 21688379297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 114501458. -/
theorem cell9_meet : iter 25 2409819922 = iter 25 21688379297 := by
  decide +kernel
/-- Cell 10 at j = 4085: u = 163 + 4085*2048 = 8366243, B = 4818956050, arrivals 99/210. -/
theorem cell10_arrivals :
    iter 99 4818956050 = 1 ∧ iter 210 43370604449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4818956050 ↔ P 43370604449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4818956050 ≠ iter k 43370604449 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4085: u = 1187 + 4085*4096 = 16733347, B = 9638407954, arrivals 203/127. -/
theorem cell11_arrivals :
    iter 203 9638407954 = 1 ∧ iter 127 86745671585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9638407954 ↔ P 86745671585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 9638407954 = iter 202 86745671585 := by
  decide +kernel
/-- Cell 12 at j = 4085: u = 7331 + 4085*8192 = 33471651, B = 19279671058, arrivals 150/150. -/
theorem cell12_arrivals :
    iter 150 19279671058 = 1 ∧ iter 150 173517039521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19279671058 ↔ P 173517039521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 416. -/
theorem cell12_meet : iter 138 19279671058 = iter 138 173517039521 := by
  decide +kernel
/-- Cell 13 at j = 4085: u = 3235 + 4085*16384 = 66931875, B = 38552760082, arrivals 102/102. -/
theorem cell13_arrivals :
    iter 102 38552760082 = 1 ∧ iter 102 346974840737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38552760082 ↔ P 346974840737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 32, value 128799578. -/
theorem cell13_meet : iter 32 38552760082 = iter 32 346974840737 := by
  decide +kernel
/-- Cell 14 at j = 4085: u = 11427 + 4085*32768 = 133868707, B = 77108375314, arrivals 103/225. -/
theorem cell14_arrivals :
    iter 103 77108375314 = 1 ∧ iter 225 693975377825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77108375314 ↔ P 693975377825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 77108375314 = iter 224 693975377825 := by
  decide +kernel
/-- Cell 16 at j = 4085: u = 27811 + 4085*131072 = 535456931, B = 308423192338, arrivals 189/208. -/
theorem cell16_arrivals :
    iter 189 308423192338 = 1 ∧ iter 208 2775808731041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308423192338 ↔ P 2775808731041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 308423192338 ≠ iter k 2775808731041 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4085: u = 224419 + 4085*262144 = 1071082659, B = 616943611666, arrivals 136/190. -/
theorem cell17_arrivals :
    iter 136 616943611666 = 1 ∧ iter 190 5552492504993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616943611666 ↔ P 5552492504993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 616943611666 = iter 189 5552492504993 := by
  decide +kernel
/-- Cell 18 at j = 4085: u = 93347 + 4085*524288 = 2141809827, B = 1233682460434, arrivals 107/305. -/
theorem cell18_arrivals :
    iter 107 1233682460434 = 1 ∧ iter 305 11103142143905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233682460434 ↔ P 11103142143905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 304, value 2. -/
theorem cell18_meet : iter 304 1233682460434 = iter 304 11103142143905 := by
  decide +kernel
/-- Cell 28 at j = 4085: u = 409824419 + 4085*452984832 = 1850852863139, B = 1066091249168146, arrivals 299/223. -/
theorem cell28_arrivals :
    iter 299 1066091249168146 = 1 ∧ iter 223 9594821242513313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066091249168146 ↔ P 9594821242513313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 298, value 2. -/
theorem cell28_meet : iter 298 1066091249168146 = iter 298 9594821242513313 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 4085: [3, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37653778 ≠ iter k 338884001 ∧
    iter k 4818956050 ≠ iter k 43370604449 ∧
    iter k 308423192338 ≠ iter k 2775808731041 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4085

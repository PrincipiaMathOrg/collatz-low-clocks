set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2812.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2812, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2812 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2812.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2812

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










/-- Cell 0 at j = 2812: u = 0 + 2812*2 = 5624, B = 3239506, arrivals 79/131. -/
theorem cell0_arrivals :
    iter 79 3239506 = 1 ∧ iter 131 29155553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3239506 ↔ P 29155553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 3239506 = iter 130 29155553 := by
  decide +kernel
/-- Cell 1 at j = 2812: u = 1 + 2812*4 = 11249, B = 6479506, arrivals 175/129. -/
theorem cell1_arrivals :
    iter 175 6479506 = 1 ∧ iter 129 58315553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6479506 ↔ P 58315553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 174, value 2. -/
theorem cell1_meet : iter 174 6479506 = iter 174 58315553 := by
  decide +kernel
/-- Cell 2 at j = 2812: u = 7 + 2812*8 = 22503, B = 12961810, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 12961810 = 1 ∧ iter 92 116656289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12961810 ↔ P 116656289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 68, value 2198. -/
theorem cell2_meet : iter 68 12961810 = iter 68 116656289 := by
  decide +kernel
/-- Cell 3 at j = 2812: u = 11 + 2812*16 = 45003, B = 25921810, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 25921810 = 1 ∧ iter 134 233296289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25921810 ↔ P 233296289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 128. -/
theorem cell3_meet : iter 127 25921810 = iter 127 233296289 := by
  decide +kernel
/-- Cell 4 at j = 2812: u = 19 + 2812*32 = 90003, B = 51841810, arrivals 224/83. -/
theorem cell4_arrivals :
    iter 224 51841810 = 1 ∧ iter 83 466576289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51841810 ↔ P 466576289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51841810 ≠ iter k 466576289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2812: u = 3 + 2812*64 = 179971, B = 103663378, arrivals 160/141. -/
theorem cell5_arrivals :
    iter 160 103663378 = 1 ∧ iter 141 932970401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103663378 ↔ P 932970401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103663378 ≠ iter k 932970401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2812: u = 99 + 2812*128 = 360035, B = 207380242, arrivals 180/96. -/
theorem cell6_arrivals :
    iter 180 207380242 = 1 ∧ iter 96 1866422177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207380242 ↔ P 1866422177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 207380242 = iter 179 1866422177 := by
  decide +kernel
/-- Cell 7 at j = 2812: u = 35 + 2812*256 = 719907, B = 414666514, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 414666514 = 1 ∧ iter 135 3731998625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414666514 ↔ P 3731998625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41513474. -/
theorem cell7_meet : iter 16 414666514 = iter 16 3731998625 := by
  decide +kernel
/-- Cell 8 at j = 2812: u = 419 + 2812*512 = 1440163, B = 829533970, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 829533970 = 1 ∧ iter 136 7465805729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829533970 ↔ P 7465805729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 66, value 62498. -/
theorem cell8_meet : iter 66 829533970 = iter 66 7465805729 := by
  decide +kernel
/-- Cell 9 at j = 2812: u = 675 + 2812*1024 = 2880163, B = 1658973970, arrivals 88/183. -/
theorem cell9_arrivals :
    iter 88 1658973970 = 1 ∧ iter 183 14930765729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1658973970 ↔ P 14930765729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1658973970 ≠ iter k 14930765729 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2812: u = 163 + 2812*2048 = 5759139, B = 3317264146, arrivals 146/157. -/
theorem cell10_arrivals :
    iter 146 3317264146 = 1 ∧ iter 157 29855377313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3317264146 ↔ P 29855377313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3317264146 ≠ iter k 29855377313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2812: u = 1187 + 2812*4096 = 11519139, B = 6635024146, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6635024146 = 1 ∧ iter 185 59715217313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6635024146 ↔ P 59715217313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 118222517. -/
theorem cell11_meet : iter 28 6635024146 = iter 28 59715217313 := by
  decide +kernel
/-- Cell 12 at j = 2812: u = 7331 + 2812*8192 = 23043235, B = 13272903442, arrivals 167/232. -/
theorem cell12_arrivals :
    iter 167 13272903442 = 1 ∧ iter 232 119456130977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13272903442 ↔ P 119456130977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13272903442 ≠ iter k 119456130977 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2812: u = 3235 + 2812*16384 = 46075043, B = 26539224850, arrivals 160/160. -/
theorem cell13_arrivals :
    iter 160 26539224850 = 1 ∧ iter 160 238853023649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26539224850 ↔ P 238853023649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 77, value 2135153. -/
theorem cell13_meet : iter 77 26539224850 = iter 77 238853023649 := by
  decide +kernel
/-- Cell 14 at j = 2812: u = 11427 + 2812*32768 = 92155043, B = 53081304850, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 53081304850 = 1 ∧ iter 169 477731743649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53081304850 ↔ P 477731743649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 81, value 29657. -/
theorem cell14_meet : iter 81 53081304850 = iter 81 477731743649 := by
  decide +kernel
/-- Cell 16 at j = 2812: u = 27811 + 2812*131072 = 368602275, B = 212314910482, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 212314910482 = 1 ∧ iter 163 1910834194337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212314910482 ↔ P 1910834194337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 709315508. -/
theorem cell16_meet : iter 32 212314910482 = iter 32 1910834194337 := by
  decide +kernel
/-- Cell 17 at j = 2812: u = 224419 + 2812*262144 = 737373347, B = 424727047954, arrivals 164/145. -/
theorem cell17_arrivals :
    iter 164 424727047954 = 1 ∧ iter 145 3822543431585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424727047954 ↔ P 3822543431585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 424727047954 ≠ iter k 3822543431585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2812: u = 93347 + 2812*524288 = 1474391203, B = 849249333010, arrivals 149/149. -/
theorem cell18_arrivals :
    iter 149 849249333010 = 1 ∧ iter 149 7643243997089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 849249333010 ↔ P 7643243997089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 90, value 225191. -/
theorem cell18_meet : iter 90 849249333010 = iter 90 7643243997089 := by
  decide +kernel
/-- Cell 28 at j = 2812: u = 409824419 + 2812*452984832 = 1274203172003, B = 733941027073810, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 733941027073810 = 1 ∧ iter 243 6605469243664289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733941027073810 ↔ P 6605469243664289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 64, value 2730598391. -/
theorem cell28_meet : iter 64 733941027073810 = iter 64 6605469243664289 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2812: [4, 5, 9, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 51841810 ≠ iter k 466576289 ∧
    iter k 103663378 ≠ iter k 932970401 ∧
    iter k 1658973970 ≠ iter k 14930765729 ∧
    iter k 3317264146 ≠ iter k 29855377313 ∧
    iter k 13272903442 ≠ iter k 119456130977 ∧
    iter k 424727047954 ≠ iter k 3822543431585 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2812

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2151.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2151, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2151 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2151.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2151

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










/-- Cell 0 at j = 2151: u = 0 + 2151*2 = 4302, B = 2478034, arrivals 96/96. -/
theorem cell0_arrivals :
    iter 96 2478034 = 1 ∧ iter 96 22302305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2478034 ↔ P 22302305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 49, value 100703. -/
theorem cell0_meet : iter 49 2478034 = iter 49 22302305 := by
  decide +kernel
/-- Cell 1 at j = 2151: u = 1 + 2151*4 = 8605, B = 4956562, arrivals 59/97. -/
theorem cell1_arrivals :
    iter 59 4956562 = 1 ∧ iter 97 44609057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4956562 ↔ P 44609057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 96, value 2. -/
theorem cell1_meet : iter 96 4956562 = iter 96 44609057 := by
  decide +kernel
/-- Cell 2 at j = 2151: u = 7 + 2151*8 = 17215, B = 9915922, arrivals 98/98. -/
theorem cell2_arrivals :
    iter 98 9915922 = 1 ∧ iter 98 89243297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9915922 ↔ P 89243297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 76, value 533. -/
theorem cell2_meet : iter 76 9915922 = iter 76 89243297 := by
  decide +kernel
/-- Cell 3 at j = 2151: u = 11 + 2151*16 = 34427, B = 19830034, arrivals 99/202. -/
theorem cell3_arrivals :
    iter 99 19830034 = 1 ∧ iter 202 178470305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19830034 ↔ P 178470305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19830034 ≠ iter k 178470305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2151: u = 19 + 2151*32 = 68851, B = 39658258, arrivals 138/157. -/
theorem cell4_arrivals :
    iter 138 39658258 = 1 ∧ iter 157 356924321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39658258 ↔ P 356924321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39658258 ≠ iter k 356924321 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2151: u = 3 + 2151*64 = 137667, B = 79296274, arrivals 131/150. -/
theorem cell5_arrivals :
    iter 131 79296274 = 1 ∧ iter 150 713666465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79296274 ↔ P 713666465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 79296274 ≠ iter k 713666465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2151: u = 99 + 2151*128 = 275427, B = 158646034, arrivals 102/140. -/
theorem cell6_arrivals :
    iter 102 158646034 = 1 ∧ iter 140 1427814305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158646034 ↔ P 1427814305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 158646034 = iter 139 1427814305 := by
  decide +kernel
/-- Cell 7 at j = 2151: u = 35 + 2151*256 = 550691, B = 317198098, arrivals 149/130. -/
theorem cell7_arrivals :
    iter 149 317198098 = 1 ∧ iter 130 2854782881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317198098 ↔ P 2854782881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 317198098 ≠ iter k 2854782881 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2151: u = 419 + 2151*512 = 1101731, B = 634597138, arrivals 123/142. -/
theorem cell8_arrivals :
    iter 123 634597138 = 1 ∧ iter 142 5711374241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634597138 ↔ P 5711374241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 634597138 ≠ iter k 5711374241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2151: u = 675 + 2151*1024 = 2203299, B = 1269100306, arrivals 105/135. -/
theorem cell9_arrivals :
    iter 105 1269100306 = 1 ∧ iter 135 11421902753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1269100306 ↔ P 11421902753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 134, value 2. -/
theorem cell9_meet : iter 134 1269100306 = iter 134 11421902753 := by
  decide +kernel
/-- Cell 10 at j = 2151: u = 163 + 2151*2048 = 4405411, B = 2537516818, arrivals 106/152. -/
theorem cell10_arrivals :
    iter 106 2537516818 = 1 ∧ iter 152 22837651361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2537516818 ↔ P 22837651361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 2537516818 = iter 151 22837651361 := by
  decide +kernel
/-- Cell 11 at j = 2151: u = 1187 + 2151*4096 = 8811683, B = 5075529490, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 5075529490 = 1 ∧ iter 145 45679765409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5075529490 ↔ P 45679765409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 64, value 18884. -/
theorem cell11_meet : iter 64 5075529490 = iter 64 45679765409 := by
  decide +kernel
/-- Cell 12 at j = 2151: u = 7331 + 2151*8192 = 17628323, B = 10153914130, arrivals 211/219. -/
theorem cell12_arrivals :
    iter 211 10153914130 = 1 ∧ iter 219 91385227169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10153914130 ↔ P 91385227169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 218, value 2. -/
theorem cell12_meet : iter 218 10153914130 = iter 218 91385227169 := by
  decide +kernel
/-- Cell 13 at j = 2151: u = 3235 + 2151*16384 = 35245219, B = 20301246226, arrivals 109/220. -/
theorem cell13_arrivals :
    iter 109 20301246226 = 1 ∧ iter 220 182711216033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20301246226 ↔ P 182711216033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20301246226 ≠ iter k 182711216033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2151: u = 11427 + 2151*32768 = 70495395, B = 40605347602, arrivals 213/213. -/
theorem cell14_arrivals :
    iter 213 40605347602 = 1 ∧ iter 213 365448128417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40605347602 ↔ P 365448128417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 103, value 232832. -/
theorem cell14_meet : iter 103 40605347602 = iter 103 365448128417 := by
  decide +kernel
/-- Cell 16 at j = 2151: u = 27811 + 2151*131072 = 281963683, B = 162411081490, arrivals 196/196. -/
theorem cell16_arrivals :
    iter 196 162411081490 = 1 ∧ iter 196 1461699733409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162411081490 ↔ P 1461699733409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 114, value 12278. -/
theorem cell16_meet : iter 114 162411081490 = iter 114 1461699733409 := by
  decide +kernel
/-- Cell 17 at j = 2151: u = 224419 + 2151*262144 = 564096163, B = 324919389970, arrivals 113/346. -/
theorem cell17_arrivals :
    iter 113 324919389970 = 1 ∧ iter 346 2924274509729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324919389970 ↔ P 2924274509729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 324919389970 ≠ iter k 2924274509729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2151: u = 93347 + 2151*524288 = 1127836835, B = 649634017042, arrivals 160/160. -/
theorem cell18_arrivals :
    iter 160 649634017042 = 1 ∧ iter 160 5846706153377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649634017042 ↔ P 5846706153377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 59, value 77342003. -/
theorem cell18_meet : iter 59 649634017042 = iter 59 5846706153377 := by
  decide +kernel
/-- Cell 28 at j = 2151: u = 409824419 + 2151*452984832 = 974780198051, B = 561473394077458, arrivals 146/222. -/
theorem cell28_arrivals :
    iter 146 561473394077458 = 1 ∧ iter 222 5053260546697121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561473394077458 ↔ P 5053260546697121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 221, value 2. -/
theorem cell28_meet : iter 221 561473394077458 = iter 221 5053260546697121 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2151: [3, 4, 5, 7, 8, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19830034 ≠ iter k 178470305 ∧
    iter k 39658258 ≠ iter k 356924321 ∧
    iter k 79296274 ≠ iter k 713666465 ∧
    iter k 317198098 ≠ iter k 2854782881 ∧
    iter k 634597138 ≠ iter k 5711374241 ∧
    iter k 20301246226 ≠ iter k 182711216033 ∧
    iter k 324919389970 ≠ iter k 2924274509729 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2151

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4096.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4096, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4096 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4096.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4096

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










/-- Cell 0 at j = 4096: u = 0 + 4096*2 = 8192, B = 4718674, arrivals 184/184. -/
theorem cell0_arrivals :
    iter 184 4718674 = 1 ∧ iter 184 42468065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4718674 ↔ P 42468065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 30, value 567521. -/
theorem cell0_meet : iter 30 4718674 = iter 30 42468065 := by
  decide +kernel
/-- Cell 1 at j = 4096: u = 1 + 4096*4 = 16385, B = 9437842, arrivals 71/55. -/
theorem cell1_arrivals :
    iter 71 9437842 = 1 ∧ iter 55 84940577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9437842 ↔ P 84940577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 70, value 2. -/
theorem cell1_meet : iter 70 9437842 = iter 70 84940577 := by
  decide +kernel
/-- Cell 2 at j = 4096: u = 7 + 4096*8 = 32775, B = 18878482, arrivals 72/175. -/
theorem cell2_arrivals :
    iter 72 18878482 = 1 ∧ iter 175 169906337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18878482 ↔ P 169906337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18878482 ≠ iter k 169906337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4096: u = 11 + 4096*16 = 65547, B = 37755154, arrivals 73/111. -/
theorem cell3_arrivals :
    iter 73 37755154 = 1 ∧ iter 111 339796385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37755154 ↔ P 339796385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 110, value 2. -/
theorem cell3_meet : iter 110 37755154 = iter 110 339796385 := by
  decide +kernel
/-- Cell 4 at j = 4096: u = 19 + 4096*32 = 131091, B = 75508498, arrivals 93/196. -/
theorem cell4_arrivals :
    iter 93 75508498 = 1 ∧ iter 196 679576481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75508498 ↔ P 679576481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75508498 ≠ iter k 679576481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4096: u = 3 + 4096*64 = 262147, B = 150996754, arrivals 113/178. -/
theorem cell5_arrivals :
    iter 113 150996754 = 1 ∧ iter 178 1358970785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150996754 ↔ P 1358970785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 150996754 ≠ iter k 1358970785 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4096: u = 99 + 4096*128 = 524387, B = 302046994, arrivals 152/236. -/
theorem cell6_arrivals :
    iter 152 302046994 = 1 ∧ iter 236 2718422945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302046994 ↔ P 2718422945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 235, value 2. -/
theorem cell6_meet : iter 235 302046994 = iter 235 2718422945 := by
  decide +kernel
/-- Cell 7 at j = 4096: u = 35 + 4096*256 = 1048611, B = 604000018, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 604000018 = 1 ∧ iter 126 5436000161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604000018 ↔ P 5436000161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60468203. -/
theorem cell7_meet : iter 16 604000018 = iter 16 5436000161 := by
  decide +kernel
/-- Cell 8 at j = 4096: u = 419 + 4096*512 = 2097571, B = 1208200978, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 1208200978 = 1 ∧ iter 181 10873808801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208200978 ↔ P 10873808801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 90717392. -/
theorem cell8_meet : iter 18 1208200978 = iter 18 10873808801 := by
  decide +kernel
/-- Cell 9 at j = 4096: u = 675 + 4096*1024 = 4194979, B = 2416307986, arrivals 79/163. -/
theorem cell9_arrivals :
    iter 79 2416307986 = 1 ∧ iter 163 21746771873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2416307986 ↔ P 21746771873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 2416307986 = iter 162 21746771873 := by
  decide +kernel
/-- Cell 10 at j = 4096: u = 163 + 4096*2048 = 8388771, B = 4831932178, arrivals 156/156. -/
theorem cell10_arrivals :
    iter 156 4831932178 = 1 ∧ iter 156 43487389601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4831932178 ↔ P 43487389601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 20. -/
theorem cell10_meet : iter 150 4831932178 = iter 150 43487389601 := by
  decide +kernel
/-- Cell 11 at j = 4096: u = 1187 + 4096*4096 = 16778403, B = 9664360210, arrivals 119/195. -/
theorem cell11_arrivals :
    iter 119 9664360210 = 1 ∧ iter 195 86979241889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9664360210 ↔ P 86979241889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 9664360210 = iter 194 86979241889 := by
  decide +kernel
/-- Cell 12 at j = 4096: u = 7331 + 4096*8192 = 33561763, B = 19331575570, arrivals 180/128. -/
theorem cell12_arrivals :
    iter 180 19331575570 = 1 ∧ iter 128 173984180129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19331575570 ↔ P 173984180129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 19331575570 = iter 179 173984180129 := by
  decide +kernel
/-- Cell 13 at j = 4096: u = 3235 + 4096*16384 = 67112099, B = 38656569106, arrivals 167/159. -/
theorem cell13_arrivals :
    iter 167 38656569106 = 1 ∧ iter 159 347909121953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38656569106 ↔ P 347909121953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 38656569106 = iter 166 347909121953 := by
  decide +kernel
/-- Cell 14 at j = 4096: u = 11427 + 4096*32768 = 134229155, B = 77315993362, arrivals 160/206. -/
theorem cell14_arrivals :
    iter 160 77315993362 = 1 ∧ iter 206 695843940257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77315993362 ↔ P 695843940257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 77315993362 = iter 205 695843940257 := by
  decide +kernel
/-- Cell 16 at j = 4096: u = 27811 + 4096*131072 = 536898723, B = 309253664530, arrivals 170/170. -/
theorem cell16_arrivals :
    iter 170 309253664530 = 1 ∧ iter 170 2783282980769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309253664530 ↔ P 2783282980769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 551648765. -/
theorem cell16_meet : iter 44 309253664530 = iter 44 2783282980769 := by
  decide +kernel
/-- Cell 17 at j = 4096: u = 224419 + 4096*262144 = 1073966243, B = 618604556050, arrivals 125/133. -/
theorem cell17_arrivals :
    iter 125 618604556050 = 1 ∧ iter 133 5567441004449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618604556050 ↔ P 5567441004449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 132, value 2. -/
theorem cell17_meet : iter 132 618604556050 = iter 132 5567441004449 := by
  decide +kernel
/-- Cell 18 at j = 4096: u = 93347 + 4096*524288 = 2147576995, B = 1237004349202, arrivals 172/137. -/
theorem cell18_arrivals :
    iter 172 1237004349202 = 1 ∧ iter 137 11133039142817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237004349202 ↔ P 11133039142817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1237004349202 ≠ iter k 11133039142817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4096: u = 409824419 + 4096*452984832 = 1855835696291, B = 1068961361063698, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 1068961361063698 = 1 ∧ iter 191 9620652249573281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068961361063698 ↔ P 9620652249573281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 86, value 4535198849. -/
theorem cell28_meet : iter 86 1068961361063698 = iter 86 9620652249573281 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4096: [2, 4, 5, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18878482 ≠ iter k 169906337 ∧
    iter k 75508498 ≠ iter k 679576481 ∧
    iter k 150996754 ≠ iter k 1358970785 ∧
    iter k 1237004349202 ≠ iter k 11133039142817 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4096

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1333.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1333, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1333 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1333.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1333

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










/-- Cell 0 at j = 1333: u = 0 + 1333*2 = 2666, B = 1535698, arrivals 62/108. -/
theorem cell0_arrivals :
    iter 62 1535698 = 1 ∧ iter 108 13821281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1535698 ↔ P 13821281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 1535698 = iter 107 13821281 := by
  decide +kernel
/-- Cell 1 at j = 1333: u = 1 + 1333*4 = 5333, B = 3071890, arrivals 147/185. -/
theorem cell1_arrivals :
    iter 147 3071890 = 1 ∧ iter 185 27647009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3071890 ↔ P 27647009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 3071890 = iter 184 27647009 := by
  decide +kernel
/-- Cell 2 at j = 1333: u = 7 + 1333*8 = 10671, B = 6146578, arrivals 167/167. -/
theorem cell2_arrivals :
    iter 167 6146578 = 1 ∧ iter 167 55319201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6146578 ↔ P 55319201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 46838. -/
theorem cell2_meet : iter 53 6146578 = iter 53 55319201 := by
  decide +kernel
/-- Cell 3 at j = 1333: u = 11 + 1333*16 = 21339, B = 12291346, arrivals 141/130. -/
theorem cell3_arrivals :
    iter 141 12291346 = 1 ∧ iter 130 110622113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12291346 ↔ P 110622113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12291346 ≠ iter k 110622113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1333: u = 19 + 1333*32 = 42675, B = 24580882, arrivals 169/150. -/
theorem cell4_arrivals :
    iter 169 24580882 = 1 ∧ iter 150 221227937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24580882 ↔ P 221227937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24580882 ≠ iter k 221227937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1333: u = 3 + 1333*64 = 85315, B = 49141522, arrivals 151/189. -/
theorem cell5_arrivals :
    iter 151 49141522 = 1 ∧ iter 189 442273697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49141522 ↔ P 442273697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 49141522 = iter 188 442273697 := by
  decide +kernel
/-- Cell 6 at j = 1333: u = 99 + 1333*128 = 170723, B = 98336530, arrivals 144/144. -/
theorem cell6_arrivals :
    iter 144 98336530 = 1 ∧ iter 144 885028769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98336530 ↔ P 885028769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 53221718. -/
theorem cell6_meet : iter 31 98336530 = iter 31 885028769 := by
  decide +kernel
/-- Cell 7 at j = 1333: u = 35 + 1333*256 = 341283, B = 196579090, arrivals 115/80. -/
theorem cell7_arrivals :
    iter 115 196579090 = 1 ∧ iter 80 1769211809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196579090 ↔ P 1769211809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 196579090 ≠ iter k 1769211809 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1333: u = 419 + 1333*512 = 682915, B = 393359122, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 393359122 = 1 ∧ iter 130 3540232097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393359122 ↔ P 3540232097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 37380548. -/
theorem cell8_meet : iter 24 393359122 = iter 24 3540232097 := by
  decide +kernel
/-- Cell 9 at j = 1333: u = 675 + 1333*1024 = 1365667, B = 786624274, arrivals 220/128. -/
theorem cell9_arrivals :
    iter 220 786624274 = 1 ∧ iter 128 7079618465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786624274 ↔ P 7079618465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 219, value 2. -/
theorem cell9_meet : iter 219 786624274 = iter 219 7079618465 := by
  decide +kernel
/-- Cell 10 at j = 1333: u = 163 + 1333*2048 = 2730147, B = 1572564754, arrivals 156/183. -/
theorem cell10_arrivals :
    iter 156 1572564754 = 1 ∧ iter 183 14153082785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1572564754 ↔ P 14153082785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1572564754 ≠ iter k 14153082785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1333: u = 1187 + 1333*4096 = 5461155, B = 3145625362, arrivals 111/195. -/
theorem cell11_arrivals :
    iter 111 3145625362 = 1 ∧ iter 195 28310628257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3145625362 ↔ P 28310628257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 3145625362 = iter 194 28310628257 := by
  decide +kernel
/-- Cell 12 at j = 1333: u = 7331 + 1333*8192 = 10927267, B = 6294105874, arrivals 177/185. -/
theorem cell12_arrivals :
    iter 177 6294105874 = 1 ∧ iter 185 56646952865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6294105874 ↔ P 56646952865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 6294105874 = iter 184 56646952865 := by
  decide +kernel
/-- Cell 13 at j = 1333: u = 3235 + 1333*16384 = 21843107, B = 12581629714, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 12581629714 = 1 ∧ iter 159 113234667425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12581629714 ↔ P 113234667425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 19949510. -/
theorem cell13_meet : iter 41 12581629714 = iter 41 113234667425 := by
  decide +kernel
/-- Cell 14 at j = 1333: u = 11427 + 1333*32768 = 43691171, B = 25166114578, arrivals 160/179. -/
theorem cell14_arrivals :
    iter 160 25166114578 = 1 ∧ iter 179 226495031201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25166114578 ↔ P 226495031201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25166114578 ≠ iter k 226495031201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1333: u = 27811 + 1333*131072 = 174746787, B = 100654149394, arrivals 162/211. -/
theorem cell16_arrivals :
    iter 162 100654149394 = 1 ∧ iter 211 905887344545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100654149394 ↔ P 905887344545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 100654149394 ≠ iter k 905887344545 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1333: u = 224419 + 1333*262144 = 349662371, B = 201405525778, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 201405525778 = 1 ∧ iter 155 1812649732001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201405525778 ↔ P 1812649732001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 149, value 20. -/
theorem cell17_meet : iter 149 201405525778 = iter 149 1812649732001 := by
  decide +kernel
/-- Cell 18 at j = 1333: u = 93347 + 1333*524288 = 698969251, B = 402606288658, arrivals 140/175. -/
theorem cell18_arrivals :
    iter 140 402606288658 = 1 ∧ iter 175 3623456597921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402606288658 ↔ P 3623456597921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 402606288658 ≠ iter k 3623456597921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1333: u = 409824419 + 1333*452984832 = 604238605475, B = 348041436753682, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 348041436753682 = 1 ∧ iter 180 3132372930783137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348041436753682 ↔ P 3132372930783137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 2728294859. -/
theorem cell28_meet : iter 55 348041436753682 = iter 55 3132372930783137 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1333: [3, 4, 7, 10, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12291346 ≠ iter k 110622113 ∧
    iter k 24580882 ≠ iter k 221227937 ∧
    iter k 196579090 ≠ iter k 1769211809 ∧
    iter k 1572564754 ≠ iter k 14153082785 ∧
    iter k 25166114578 ≠ iter k 226495031201 ∧
    iter k 100654149394 ≠ iter k 905887344545 ∧
    iter k 402606288658 ≠ iter k 3623456597921 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1333

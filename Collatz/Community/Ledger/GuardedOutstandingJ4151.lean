set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4151.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4151, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4151 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4151.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4151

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










/-- Cell 0 at j = 4151: u = 0 + 4151*2 = 8302, B = 4782034, arrivals 100/70. -/
theorem cell0_arrivals :
    iter 100 4782034 = 1 ∧ iter 70 43038305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4782034 ↔ P 43038305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 4782034 = iter 99 43038305 := by
  decide +kernel
/-- Cell 1 at j = 4151: u = 1 + 4151*4 = 16605, B = 9564562, arrivals 82/220. -/
theorem cell1_arrivals :
    iter 82 9564562 = 1 ∧ iter 220 86081057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9564562 ↔ P 86081057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 219, value 2. -/
theorem cell1_meet : iter 219 9564562 = iter 219 86081057 := by
  decide +kernel
/-- Cell 2 at j = 4151: u = 7 + 4151*8 = 33215, B = 19131922, arrivals 175/91. -/
theorem cell2_arrivals :
    iter 175 19131922 = 1 ∧ iter 91 172187297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19131922 ↔ P 172187297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 19131922 = iter 174 172187297 := by
  decide +kernel
/-- Cell 3 at j = 4151: u = 11 + 4151*16 = 66427, B = 38262034, arrivals 73/176. -/
theorem cell3_arrivals :
    iter 73 38262034 = 1 ∧ iter 176 344358305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38262034 ↔ P 344358305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38262034 ≠ iter k 344358305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4151: u = 19 + 4151*32 = 132851, B = 76522258, arrivals 158/104. -/
theorem cell4_arrivals :
    iter 158 76522258 = 1 ∧ iter 104 688700321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76522258 ↔ P 688700321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 76522258 = iter 157 688700321 := by
  decide +kernel
/-- Cell 5 at j = 4151: u = 3 + 4151*64 = 265667, B = 153024274, arrivals 132/105. -/
theorem cell5_arrivals :
    iter 132 153024274 = 1 ∧ iter 105 1377218465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153024274 ↔ P 1377218465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 153024274 ≠ iter k 1377218465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4151: u = 99 + 4151*128 = 531427, B = 306102034, arrivals 190/179. -/
theorem cell6_arrivals :
    iter 190 306102034 = 1 ∧ iter 179 2754918305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306102034 ↔ P 2754918305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 306102034 ≠ iter k 2754918305 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4151: u = 35 + 4151*256 = 1062691, B = 612110098, arrivals 156/172. -/
theorem cell7_arrivals :
    iter 156 612110098 = 1 ∧ iter 172 5508990881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612110098 ↔ P 5508990881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 612110098 = iter 171 5508990881 := by
  decide +kernel
/-- Cell 8 at j = 4151: u = 419 + 4151*512 = 2125731, B = 1224421138, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 1224421138 = 1 ∧ iter 181 11019790241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224421138 ↔ P 11019790241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 38785196. -/
theorem cell8_meet : iter 24 1224421138 = iter 24 11019790241 := by
  decide +kernel
/-- Cell 9 at j = 4151: u = 675 + 4151*1024 = 4251299, B = 2448748306, arrivals 106/106. -/
theorem cell9_arrivals :
    iter 106 2448748306 = 1 ∧ iter 106 22038734753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2448748306 ↔ P 22038734753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 25855805. -/
theorem cell9_meet : iter 24 2448748306 = iter 24 22038734753 := by
  decide +kernel
/-- Cell 10 at j = 4151: u = 163 + 4151*2048 = 8501411, B = 4896812818, arrivals 110/99. -/
theorem cell10_arrivals :
    iter 110 4896812818 = 1 ∧ iter 99 44071315361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4896812818 ↔ P 44071315361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4896812818 ≠ iter k 44071315361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4151: u = 1187 + 4151*4096 = 17003683, B = 9794121490, arrivals 100/127. -/
theorem cell11_arrivals :
    iter 100 9794121490 = 1 ∧ iter 127 88147093409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9794121490 ↔ P 88147093409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9794121490 ≠ iter k 88147093409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4151: u = 7331 + 4151*8192 = 34012323, B = 19591098130, arrivals 139/109. -/
theorem cell12_arrivals :
    iter 139 19591098130 = 1 ∧ iter 109 176319883169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19591098130 ↔ P 176319883169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 19591098130 = iter 138 176319883169 := by
  decide +kernel
/-- Cell 13 at j = 4151: u = 3235 + 4151*16384 = 68013219, B = 39175614226, arrivals 162/289. -/
theorem cell13_arrivals :
    iter 162 39175614226 = 1 ∧ iter 289 352580528033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39175614226 ↔ P 352580528033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39175614226 ≠ iter k 352580528033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4151: u = 11427 + 4151*32768 = 136031395, B = 78354083602, arrivals 168/168. -/
theorem cell14_arrivals :
    iter 168 78354083602 = 1 ∧ iter 168 705186752417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78354083602 ↔ P 705186752417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 62119352. -/
theorem cell14_meet : iter 42 78354083602 = iter 42 705186752417 := by
  decide +kernel
/-- Cell 16 at j = 4151: u = 27811 + 4151*131072 = 544107683, B = 313406025490, arrivals 143/116. -/
theorem cell16_arrivals :
    iter 143 313406025490 = 1 ∧ iter 116 2820654229409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313406025490 ↔ P 2820654229409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 313406025490 ≠ iter k 2820654229409 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4151: u = 224419 + 4151*262144 = 1088384163, B = 626909277970, arrivals 201/144. -/
theorem cell17_arrivals :
    iter 201 626909277970 = 1 ∧ iter 144 5642183501729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626909277970 ↔ P 5642183501729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 626909277970 ≠ iter k 5642183501729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4151: u = 93347 + 4151*524288 = 2176412835, B = 1253613793042, arrivals 172/183. -/
theorem cell18_arrivals :
    iter 172 1253613793042 = 1 ∧ iter 183 11282524137377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1253613793042 ↔ P 11282524137377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1253613793042 ≠ iter k 11282524137377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4151: u = 409824419 + 4151*452984832 = 1880749862051, B = 1083311920541458, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 1083311920541458 = 1 ∧ iter 196 9749807284873121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083311920541458 ↔ P 9749807284873121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 190856205335. -/
theorem cell28_meet : iter 41 1083311920541458 = iter 41 9749807284873121 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 4151: [3, 5, 6, 10, 11, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 38262034 ≠ iter k 344358305 ∧
    iter k 153024274 ≠ iter k 1377218465 ∧
    iter k 306102034 ≠ iter k 2754918305 ∧
    iter k 4896812818 ≠ iter k 44071315361 ∧
    iter k 9794121490 ≠ iter k 88147093409 ∧
    iter k 39175614226 ≠ iter k 352580528033 ∧
    iter k 313406025490 ≠ iter k 2820654229409 ∧
    iter k 626909277970 ≠ iter k 5642183501729 ∧
    iter k 1253613793042 ≠ iter k 11282524137377 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4151

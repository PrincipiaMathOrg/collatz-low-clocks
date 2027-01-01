set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 810.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 810, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 810 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 810.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ810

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










/-- Cell 0 at j = 810: u = 0 + 810*2 = 1620, B = 933202, arrivals 177/104. -/
theorem cell0_arrivals :
    iter 177 933202 = 1 ∧ iter 104 8398817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933202 ↔ P 8398817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 933202 ≠ iter k 8398817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 810: u = 1 + 810*4 = 3241, B = 1866898, arrivals 67/105. -/
theorem cell1_arrivals :
    iter 67 1866898 = 1 ∧ iter 105 16802081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1866898 ↔ P 16802081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 1866898 = iter 104 16802081 := by
  decide +kernel
/-- Cell 2 at j = 810: u = 7 + 810*8 = 6487, B = 3736594, arrivals 68/198. -/
theorem cell2_arrivals :
    iter 68 3736594 = 1 ∧ iter 198 33629345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3736594 ↔ P 33629345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 197, value 2. -/
theorem cell2_meet : iter 197 3736594 = iter 197 33629345 := by
  decide +kernel
/-- Cell 3 at j = 810: u = 11 + 810*16 = 12971, B = 7471378, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 7471378 = 1 ∧ iter 96 67242401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7471378 ↔ P 67242401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 299531. -/
theorem cell3_meet : iter 30 7471378 = iter 30 67242401 := by
  decide +kernel
/-- Cell 4 at j = 810: u = 19 + 810*32 = 25939, B = 14940946, arrivals 92/70. -/
theorem cell4_arrivals :
    iter 92 14940946 = 1 ∧ iter 70 134468513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14940946 ↔ P 134468513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 91, value 2. -/
theorem cell4_meet : iter 91 14940946 = iter 91 134468513 := by
  decide +kernel
/-- Cell 5 at j = 810: u = 3 + 810*64 = 51843, B = 29861650, arrivals 220/220. -/
theorem cell5_arrivals :
    iter 220 29861650 = 1 ∧ iter 220 268754849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29861650 ↔ P 268754849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 958817. -/
theorem cell5_meet : iter 43 29861650 = iter 43 268754849 := by
  decide +kernel
/-- Cell 6 at j = 810: u = 99 + 810*128 = 103779, B = 59776786, arrivals 156/156. -/
theorem cell6_arrivals :
    iter 156 59776786 = 1 ∧ iter 156 537991073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59776786 ↔ P 537991073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 5049362. -/
theorem cell6_meet : iter 21 59776786 = iter 21 537991073 := by
  decide +kernel
/-- Cell 7 at j = 810: u = 35 + 810*256 = 207395, B = 119459602, arrivals 157/203. -/
theorem cell7_arrivals :
    iter 157 119459602 = 1 ∧ iter 203 1075136417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119459602 ↔ P 1075136417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 202, value 2. -/
theorem cell7_meet : iter 202 119459602 = iter 202 1075136417 := by
  decide +kernel
/-- Cell 8 at j = 810: u = 419 + 810*512 = 415139, B = 239120146, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 239120146 = 1 ∧ iter 158 2152081313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239120146 ↔ P 2152081313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 60595634. -/
theorem cell8_meet : iter 21 239120146 = iter 21 2152081313 := by
  decide +kernel
/-- Cell 9 at j = 810: u = 675 + 810*1024 = 830115, B = 478146322, arrivals 97/186. -/
theorem cell9_arrivals :
    iter 97 478146322 = 1 ∧ iter 186 4303316897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478146322 ↔ P 4303316897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 478146322 ≠ iter k 4303316897 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 810: u = 163 + 810*2048 = 1659043, B = 955608850, arrivals 141/130. -/
theorem cell10_arrivals :
    iter 141 955608850 = 1 ∧ iter 130 8600479649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955608850 ↔ P 8600479649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 955608850 ≠ iter k 8600479649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 810: u = 1187 + 810*4096 = 3318947, B = 1911713554, arrivals 115/134. -/
theorem cell11_arrivals :
    iter 115 1911713554 = 1 ∧ iter 134 17205421985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1911713554 ↔ P 17205421985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1911713554 ≠ iter k 17205421985 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 810: u = 7331 + 810*8192 = 6642851, B = 3826282258, arrivals 208/100. -/
theorem cell12_arrivals :
    iter 208 3826282258 = 1 ∧ iter 100 34436540321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3826282258 ↔ P 34436540321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 3826282258 = iter 207 34436540321 := by
  decide +kernel
/-- Cell 13 at j = 810: u = 3235 + 810*16384 = 13274275, B = 7645982482, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 7645982482 = 1 ∧ iter 163 68813842337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7645982482 ↔ P 68813842337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 7184306. -/
theorem cell13_meet : iter 37 7645982482 = iter 37 68813842337 := by
  decide +kernel
/-- Cell 14 at j = 810: u = 11427 + 810*32768 = 26553507, B = 15294820114, arrivals 186/186. -/
theorem cell14_arrivals :
    iter 186 15294820114 = 1 ∧ iter 186 137653381025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15294820114 ↔ P 137653381025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 5348. -/
theorem cell14_meet : iter 153 15294820114 = iter 153 137653381025 := by
  decide +kernel
/-- Cell 16 at j = 810: u = 27811 + 810*131072 = 106196131, B = 61168971538, arrivals 250/166. -/
theorem cell16_arrivals :
    iter 250 61168971538 = 1 ∧ iter 166 550520743841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61168971538 ↔ P 550520743841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 249, value 2. -/
theorem cell16_meet : iter 249 61168971538 = iter 249 550520743841 := by
  decide +kernel
/-- Cell 17 at j = 810: u = 224419 + 810*262144 = 212561059, B = 122435170066, arrivals 213/205. -/
theorem cell17_arrivals :
    iter 213 122435170066 = 1 ∧ iter 205 1101916530593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122435170066 ↔ P 1101916530593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 122435170066 = iter 212 1101916530593 := by
  decide +kernel
/-- Cell 18 at j = 810: u = 93347 + 810*524288 = 424766627, B = 244665577234, arrivals 214/168. -/
theorem cell18_arrivals :
    iter 214 244665577234 = 1 ∧ iter 168 2201990195105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244665577234 ↔ P 2201990195105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 213, value 2. -/
theorem cell18_meet : iter 213 244665577234 = iter 213 2201990195105 := by
  decide +kernel
/-- Cell 28 at j = 810: u = 409824419 + 810*452984832 = 367327538339, B = 211580662083346, arrivals 295/219. -/
theorem cell28_arrivals :
    iter 295 211580662083346 = 1 ∧ iter 219 1904225958750113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211580662083346 ↔ P 1904225958750113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 294, value 2. -/
theorem cell28_meet : iter 294 211580662083346 = iter 294 1904225958750113 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 810: [0, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 933202 ≠ iter k 8398817 ∧
    iter k 478146322 ≠ iter k 4303316897 ∧
    iter k 955608850 ≠ iter k 8600479649 ∧
    iter k 1911713554 ≠ iter k 17205421985 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ810

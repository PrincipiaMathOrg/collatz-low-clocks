set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 663.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 663, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 663 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 663.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ663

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










/-- Cell 0 at j = 663: u = 0 + 663*2 = 1326, B = 763858, arrivals 137/72. -/
theorem cell0_arrivals :
    iter 137 763858 = 1 ∧ iter 72 6874721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763858 ↔ P 6874721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 763858 ≠ iter k 6874721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 663: u = 1 + 663*4 = 2653, B = 1528210, arrivals 100/92. -/
theorem cell1_arrivals :
    iter 100 1528210 = 1 ∧ iter 92 13753889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1528210 ↔ P 13753889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 99, value 2. -/
theorem cell1_meet : iter 99 1528210 = iter 99 13753889 := by
  decide +kernel
/-- Cell 2 at j = 663: u = 7 + 663*8 = 5311, B = 3059218, arrivals 90/90. -/
theorem cell2_arrivals :
    iter 90 3059218 = 1 ∧ iter 90 27532961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3059218 ↔ P 27532961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 33, value 413930. -/
theorem cell2_meet : iter 33 3059218 = iter 33 27532961 := by
  decide +kernel
/-- Cell 3 at j = 663: u = 11 + 663*16 = 10619, B = 6116626, arrivals 94/129. -/
theorem cell3_arrivals :
    iter 94 6116626 = 1 ∧ iter 129 55049633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6116626 ↔ P 55049633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6116626 ≠ iter k 55049633 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 663: u = 19 + 663*32 = 21235, B = 12231442, arrivals 95/130. -/
theorem cell4_arrivals :
    iter 95 12231442 = 1 ∧ iter 130 110082977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12231442 ↔ P 110082977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12231442 ≠ iter k 110082977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 663: u = 3 + 663*64 = 42435, B = 24442642, arrivals 134/142. -/
theorem cell5_arrivals :
    iter 134 24442642 = 1 ∧ iter 142 219983777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24442642 ↔ P 219983777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 24442642 = iter 141 219983777 := by
  decide +kernel
/-- Cell 6 at j = 663: u = 99 + 663*128 = 84963, B = 48938770, arrivals 132/208. -/
theorem cell6_arrivals :
    iter 132 48938770 = 1 ∧ iter 208 440448929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48938770 ↔ P 440448929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 207, value 2. -/
theorem cell6_meet : iter 207 48938770 = iter 207 440448929 := by
  decide +kernel
/-- Cell 7 at j = 663: u = 35 + 663*256 = 169763, B = 97783570, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 97783570 = 1 ∧ iter 144 880052129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97783570 ↔ P 880052129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 85, value 7472. -/
theorem cell7_meet : iter 85 97783570 = iter 85 880052129 := by
  decide +kernel
/-- Cell 8 at j = 663: u = 419 + 663*512 = 339875, B = 195768082, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 195768082 = 1 ∧ iter 99 1761912737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195768082 ↔ P 1761912737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 3100610. -/
theorem cell8_meet : iter 25 195768082 = iter 25 1761912737 := by
  decide +kernel
/-- Cell 9 at j = 663: u = 675 + 663*1024 = 679587, B = 391442194, arrivals 135/97. -/
theorem cell9_arrivals :
    iter 135 391442194 = 1 ∧ iter 97 3522979745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391442194 ↔ P 3522979745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 134, value 2. -/
theorem cell9_meet : iter 134 391442194 = iter 134 3522979745 := by
  decide +kernel
/-- Cell 10 at j = 663: u = 163 + 663*2048 = 1357987, B = 782200594, arrivals 136/136. -/
theorem cell10_arrivals :
    iter 136 782200594 = 1 ∧ iter 136 7039805345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782200594 ↔ P 7039805345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 98, value 47843. -/
theorem cell10_meet : iter 98 782200594 = iter 98 7039805345 := by
  decide +kernel
/-- Cell 11 at j = 663: u = 1187 + 663*4096 = 2716835, B = 1564897042, arrivals 156/99. -/
theorem cell11_arrivals :
    iter 156 1564897042 = 1 ∧ iter 99 14084073377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1564897042 ↔ P 14084073377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1564897042 ≠ iter k 14084073377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 663: u = 7331 + 663*8192 = 5438627, B = 3132649234, arrivals 103/138. -/
theorem cell12_arrivals :
    iter 103 3132649234 = 1 ∧ iter 138 28193843105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3132649234 ↔ P 28193843105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3132649234 ≠ iter k 28193843105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 663: u = 3235 + 663*16384 = 10865827, B = 6258716434, arrivals 158/204. -/
theorem cell13_arrivals :
    iter 158 6258716434 = 1 ∧ iter 204 56328447905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6258716434 ↔ P 56328447905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 203, value 2. -/
theorem cell13_meet : iter 203 6258716434 = iter 203 56328447905 := by
  decide +kernel
/-- Cell 14 at j = 663: u = 11427 + 663*32768 = 21736611, B = 12520288018, arrivals 121/308. -/
theorem cell14_arrivals :
    iter 121 12520288018 = 1 ∧ iter 308 112682592161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12520288018 ↔ P 112682592161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12520288018 ≠ iter k 112682592161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 663: u = 27811 + 663*131072 = 86928547, B = 50070843154, arrivals 199/199. -/
theorem cell16_arrivals :
    iter 199 50070843154 = 1 ∧ iter 199 450637588385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50070843154 ↔ P 450637588385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 113, value 7571. -/
theorem cell16_meet : iter 113 50070843154 = iter 113 450637588385 := by
  decide +kernel
/-- Cell 17 at j = 663: u = 224419 + 663*262144 = 174025891, B = 100238913298, arrivals 108/227. -/
theorem cell17_arrivals :
    iter 108 100238913298 = 1 ∧ iter 227 902150219681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100238913298 ↔ P 902150219681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 100238913298 ≠ iter k 902150219681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 663: u = 93347 + 663*524288 = 347696291, B = 200273063698, arrivals 98/201. -/
theorem cell18_arrivals :
    iter 98 200273063698 = 1 ∧ iter 201 1802457573281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200273063698 ↔ P 1802457573281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 200273063698 ≠ iter k 1802457573281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 663: u = 409824419 + 663*452984832 = 300738768035, B = 173225530388242, arrivals 149/168. -/
theorem cell28_arrivals :
    iter 149 173225530388242 = 1 ∧ iter 168 1559029773494177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173225530388242 ↔ P 1559029773494177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 173225530388242 ≠ iter k 1559029773494177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 663: [0, 3, 4, 11, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 763858 ≠ iter k 6874721 ∧
    iter k 6116626 ≠ iter k 55049633 ∧
    iter k 12231442 ≠ iter k 110082977 ∧
    iter k 1564897042 ≠ iter k 14084073377 ∧
    iter k 3132649234 ≠ iter k 28193843105 ∧
    iter k 12520288018 ≠ iter k 112682592161 ∧
    iter k 100238913298 ≠ iter k 902150219681 ∧
    iter k 200273063698 ≠ iter k 1802457573281 ∧
    iter k 173225530388242 ≠ iter k 1559029773494177 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ663

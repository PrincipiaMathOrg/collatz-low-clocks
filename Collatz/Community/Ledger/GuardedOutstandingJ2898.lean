set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2898.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2898, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2898 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2898.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2898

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










/-- Cell 0 at j = 2898: u = 0 + 2898*2 = 5796, B = 3338578, arrivals 109/117. -/
theorem cell0_arrivals :
    iter 109 3338578 = 1 ∧ iter 117 30047201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3338578 ↔ P 30047201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 3338578 = iter 116 30047201 := by
  decide +kernel
/-- Cell 1 at j = 2898: u = 1 + 2898*4 = 11593, B = 6677650, arrivals 110/191. -/
theorem cell1_arrivals :
    iter 110 6677650 = 1 ∧ iter 191 60098849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6677650 ↔ P 60098849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6677650 ≠ iter k 60098849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2898: u = 7 + 2898*8 = 23191, B = 13358098, arrivals 65/119. -/
theorem cell2_arrivals :
    iter 65 13358098 = 1 ∧ iter 119 120222881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13358098 ↔ P 120222881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 13358098 = iter 118 120222881 := by
  decide +kernel
/-- Cell 3 at j = 2898: u = 11 + 2898*16 = 46379, B = 26714386, arrivals 128/112. -/
theorem cell3_arrivals :
    iter 128 26714386 = 1 ∧ iter 112 240429473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26714386 ↔ P 240429473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 26714386 = iter 127 240429473 := by
  decide +kernel
/-- Cell 4 at j = 2898: u = 19 + 2898*32 = 92755, B = 53426962, arrivals 121/151. -/
theorem cell4_arrivals :
    iter 121 53426962 = 1 ∧ iter 151 480842657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53426962 ↔ P 480842657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 53426962 = iter 150 480842657 := by
  decide +kernel
/-- Cell 5 at j = 2898: u = 3 + 2898*64 = 185475, B = 106833682, arrivals 130/114. -/
theorem cell5_arrivals :
    iter 130 106833682 = 1 ∧ iter 114 961503137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106833682 ↔ P 961503137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 106833682 = iter 129 961503137 := by
  decide +kernel
/-- Cell 6 at j = 2898: u = 99 + 2898*128 = 371043, B = 213720850, arrivals 131/115. -/
theorem cell6_arrivals :
    iter 131 213720850 = 1 ∧ iter 115 1923487649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213720850 ↔ P 1923487649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 213720850 = iter 130 1923487649 := by
  decide +kernel
/-- Cell 7 at j = 2898: u = 35 + 2898*256 = 741923, B = 427347730, arrivals 100/143. -/
theorem cell7_arrivals :
    iter 100 427347730 = 1 ∧ iter 143 3846129569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427347730 ↔ P 3846129569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 427347730 ≠ iter k 3846129569 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2898: u = 419 + 2898*512 = 1484195, B = 854896402, arrivals 209/209. -/
theorem cell8_arrivals :
    iter 209 854896402 = 1 ∧ iter 209 7694067617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854896402 ↔ P 7694067617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 144426665. -/
theorem cell8_meet : iter 20 854896402 = iter 20 7694067617 := by
  decide +kernel
/-- Cell 9 at j = 2898: u = 675 + 2898*1024 = 2968227, B = 1709698834, arrivals 156/134. -/
theorem cell9_arrivals :
    iter 156 1709698834 = 1 ∧ iter 134 15387289505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1709698834 ↔ P 15387289505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 1709698834 = iter 155 15387289505 := by
  decide +kernel
/-- Cell 10 at j = 2898: u = 163 + 2898*2048 = 5935267, B = 3418713874, arrivals 173/192. -/
theorem cell10_arrivals :
    iter 173 3418713874 = 1 ∧ iter 192 30768424865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3418713874 ↔ P 30768424865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3418713874 ≠ iter k 30768424865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2898: u = 1187 + 2898*4096 = 11871395, B = 6837923602, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 6837923602 = 1 ∧ iter 174 61541312417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6837923602 ↔ P 61541312417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 68, value 1159121. -/
theorem cell11_meet : iter 68 6837923602 = iter 68 61541312417 := by
  decide +kernel
/-- Cell 12 at j = 2898: u = 7331 + 2898*8192 = 23747747, B = 13678702354, arrivals 129/259. -/
theorem cell12_arrivals :
    iter 129 13678702354 = 1 ∧ iter 259 123108321185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13678702354 ↔ P 123108321185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 258, value 2. -/
theorem cell12_meet : iter 258 13678702354 = iter 258 123108321185 := by
  decide +kernel
/-- Cell 13 at j = 2898: u = 3235 + 2898*16384 = 47484067, B = 27350822674, arrivals 106/160. -/
theorem cell13_arrivals :
    iter 106 27350822674 = 1 ∧ iter 160 246157404065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27350822674 ↔ P 246157404065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 27350822674 = iter 159 246157404065 := by
  decide +kernel
/-- Cell 14 at j = 2898: u = 11427 + 2898*32768 = 94973091, B = 54704500498, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 54704500498 = 1 ∧ iter 177 492340504481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54704500498 ↔ P 492340504481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 118, value 20936. -/
theorem cell14_meet : iter 118 54704500498 = iter 118 492340504481 := by
  decide +kernel
/-- Cell 16 at j = 2898: u = 27811 + 2898*131072 = 379874467, B = 218807693074, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 218807693074 = 1 ∧ iter 125 1969269237665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218807693074 ↔ P 1969269237665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 308393588. -/
theorem cell16_meet : iter 38 218807693074 = iter 38 1969269237665 := by
  decide +kernel
/-- Cell 17 at j = 2898: u = 224419 + 2898*262144 = 759917731, B = 437712613138, arrivals 134/134. -/
theorem cell17_arrivals :
    iter 134 437712613138 = 1 ∧ iter 134 3939413518241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437712613138 ↔ P 3939413518241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 112, value 1640. -/
theorem cell17_meet : iter 112 437712613138 = iter 112 3939413518241 := by
  decide +kernel
/-- Cell 18 at j = 2898: u = 93347 + 2898*524288 = 1519479971, B = 875220463378, arrivals 208/238. -/
theorem cell18_arrivals :
    iter 208 875220463378 = 1 ∧ iter 238 7876984170401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875220463378 ↔ P 7876984170401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 237, value 2. -/
theorem cell18_meet : iter 237 875220463378 = iter 237 7876984170401 := by
  decide +kernel
/-- Cell 28 at j = 2898: u = 409824419 + 2898*452984832 = 1313159867555, B = 756380083711762, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 756380083711762 = 1 ∧ iter 197 6807420753405857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756380083711762 ↔ P 6807420753405857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 78, value 3380711438. -/
theorem cell28_meet : iter 78 756380083711762 = iter 78 6807420753405857 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2898: [1, 7, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6677650 ≠ iter k 60098849 ∧
    iter k 427347730 ≠ iter k 3846129569 ∧
    iter k 3418713874 ≠ iter k 30768424865 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ2898

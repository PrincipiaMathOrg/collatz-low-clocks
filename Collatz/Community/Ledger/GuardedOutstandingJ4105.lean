set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4105.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4105, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4105 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4105.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4105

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










/-- Cell 0 at j = 4105: u = 0 + 4105*2 = 8210, B = 4729042, arrivals 100/84. -/
theorem cell0_arrivals :
    iter 100 4729042 = 1 ∧ iter 84 42561377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4729042 ↔ P 42561377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 4729042 = iter 99 42561377 := by
  decide +kernel
/-- Cell 1 at j = 4105: u = 1 + 4105*4 = 16421, B = 9458578, arrivals 85/174. -/
theorem cell1_arrivals :
    iter 85 9458578 = 1 ∧ iter 174 85127201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9458578 ↔ P 85127201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9458578 ≠ iter k 85127201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4105: u = 7 + 4105*8 = 32847, B = 18919954, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 18919954 = 1 ∧ iter 86 170279585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18919954 ↔ P 170279585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 66, value 4277. -/
theorem cell2_meet : iter 66 18919954 = iter 66 170279585 := by
  decide +kernel
/-- Cell 3 at j = 4105: u = 11 + 4105*16 = 65691, B = 37838098, arrivals 103/87. -/
theorem cell3_arrivals :
    iter 103 37838098 = 1 ∧ iter 87 340542881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37838098 ↔ P 340542881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 37838098 = iter 102 340542881 := by
  decide +kernel
/-- Cell 4 at j = 4105: u = 19 + 4105*32 = 131379, B = 75674386, arrivals 112/88. -/
theorem cell4_arrivals :
    iter 112 75674386 = 1 ∧ iter 88 681069473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75674386 ↔ P 681069473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 75674386 = iter 111 681069473 := by
  decide +kernel
/-- Cell 5 at j = 4105: u = 3 + 4105*64 = 262723, B = 151328530, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 151328530 = 1 ∧ iter 105 1361956769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151328530 ↔ P 1361956769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 25565525. -/
theorem cell5_meet : iter 20 151328530 = iter 20 1361956769 := by
  decide +kernel
/-- Cell 6 at j = 4105: u = 99 + 4105*128 = 525539, B = 302710546, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 302710546 = 1 ∧ iter 122 2724394913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302710546 ↔ P 2724394913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 4859795. -/
theorem cell6_meet : iter 44 302710546 = iter 44 2724394913 := by
  decide +kernel
/-- Cell 7 at j = 4105: u = 35 + 4105*256 = 1050915, B = 605327122, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 605327122 = 1 ∧ iter 191 5447944097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605327122 ↔ P 5447944097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 90901595. -/
theorem cell7_meet : iter 17 605327122 = iter 17 5447944097 := by
  decide +kernel
/-- Cell 8 at j = 4105: u = 419 + 4105*512 = 2102179, B = 1210855186, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1210855186 = 1 ∧ iter 108 10897696673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1210855186 ↔ P 10897696673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 68187512. -/
theorem cell8_meet : iter 20 1210855186 = iter 20 10897696673 := by
  decide +kernel
/-- Cell 9 at j = 4105: u = 675 + 4105*1024 = 4204195, B = 2421616402, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 2421616402 = 1 ∧ iter 109 21794547617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2421616402 ↔ P 21794547617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 68184866. -/
theorem cell9_meet : iter 21 2421616402 = iter 21 21794547617 := by
  decide +kernel
/-- Cell 10 at j = 4105: u = 163 + 4105*2048 = 8407203, B = 4842549010, arrivals 110/178. -/
theorem cell10_arrivals :
    iter 110 4842549010 = 1 ∧ iter 178 43582941089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4842549010 ↔ P 43582941089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4842549010 = iter 177 43582941089 := by
  decide +kernel
/-- Cell 11 at j = 4105: u = 1187 + 4105*4096 = 16815267, B = 9685593874, arrivals 157/203. -/
theorem cell11_arrivals :
    iter 157 9685593874 = 1 ∧ iter 203 87170344865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9685593874 ↔ P 87170344865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 9685593874 = iter 202 87170344865 := by
  decide +kernel
/-- Cell 12 at j = 4105: u = 7331 + 4105*8192 = 33635491, B = 19374042898, arrivals 96/112. -/
theorem cell12_arrivals :
    iter 96 19374042898 = 1 ∧ iter 112 174366386081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19374042898 ↔ P 174366386081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 111, value 2. -/
theorem cell12_meet : iter 111 19374042898 = iter 111 174366386081 := by
  decide +kernel
/-- Cell 13 at j = 4105: u = 3235 + 4105*16384 = 67259555, B = 38741503762, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 38741503762 = 1 ∧ iter 197 348673533857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38741503762 ↔ P 348673533857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 554735. -/
theorem cell13_meet : iter 89 38741503762 = iter 89 348673533857 := by
  decide +kernel
/-- Cell 14 at j = 4105: u = 11427 + 4105*32768 = 134524067, B = 77485862674, arrivals 98/98. -/
theorem cell14_arrivals :
    iter 98 77485862674 = 1 ∧ iter 98 697372764065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77485862674 ↔ P 697372764065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 40954016. -/
theorem cell14_meet : iter 41 77485862674 = iter 41 697372764065 := by
  decide +kernel
/-- Cell 16 at j = 4105: u = 27811 + 4105*131072 = 538078371, B = 309933141778, arrivals 189/124. -/
theorem cell16_arrivals :
    iter 189 309933141778 = 1 ∧ iter 124 2789398276001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309933141778 ↔ P 2789398276001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 309933141778 ≠ iter k 2789398276001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4105: u = 224419 + 4105*262144 = 1076325539, B = 619963510546, arrivals 133/133. -/
theorem cell17_arrivals :
    iter 133 619963510546 = 1 ∧ iter 133 5579671594913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619963510546 ↔ P 5579671594913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 110, value 344. -/
theorem cell17_meet : iter 110 619963510546 = iter 110 5579671594913 := by
  decide +kernel
/-- Cell 18 at j = 4105: u = 93347 + 4105*524288 = 2152295587, B = 1239722258194, arrivals 210/186. -/
theorem cell18_arrivals :
    iter 210 1239722258194 = 1 ∧ iter 186 11157500323745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1239722258194 ↔ P 11157500323745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 1239722258194 = iter 209 11157500323745 := by
  decide +kernel
/-- Cell 28 at j = 4105: u = 409824419 + 4105*452984832 = 1859912559779, B = 1071309634432786, arrivals 226/139. -/
theorem cell28_arrivals :
    iter 226 1071309634432786 = 1 ∧ iter 139 9641786709895073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071309634432786 ↔ P 9641786709895073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1071309634432786 ≠ iter k 9641786709895073 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 4105: [1, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9458578 ≠ iter k 85127201 ∧
    iter k 309933141778 ≠ iter k 2789398276001 ∧
    iter k 1071309634432786 ≠ iter k 9641786709895073 :=
  ⟨cell1_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4105

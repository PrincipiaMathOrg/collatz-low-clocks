set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 648.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 648, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 648 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 648.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ648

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










/-- Cell 0 at j = 648: u = 0 + 648*2 = 1296, B = 746578, arrivals 164/137. -/
theorem cell0_arrivals :
    iter 164 746578 = 1 ∧ iter 137 6719201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746578 ↔ P 6719201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 746578 ≠ iter k 6719201 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 648: u = 1 + 648*4 = 2593, B = 1493650, arrivals 81/81. -/
theorem cell1_arrivals :
    iter 81 1493650 = 1 ∧ iter 81 13442849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1493650 ↔ P 13442849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 22457. -/
theorem cell1_meet : iter 33 1493650 = iter 33 13442849 := by
  decide +kernel
/-- Cell 2 at j = 648: u = 7 + 648*8 = 5191, B = 2990098, arrivals 139/139. -/
theorem cell2_arrivals :
    iter 139 2990098 = 1 ∧ iter 139 26910881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2990098 ↔ P 26910881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 40, value 256022. -/
theorem cell2_meet : iter 40 2990098 = iter 40 26910881 := by
  decide +kernel
/-- Cell 3 at j = 648: u = 11 + 648*16 = 10379, B = 5978386, arrivals 102/186. -/
theorem cell3_arrivals :
    iter 102 5978386 = 1 ∧ iter 186 53805473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5978386 ↔ P 53805473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 185, value 2. -/
theorem cell3_meet : iter 185 5978386 = iter 185 53805473 := by
  decide +kernel
/-- Cell 4 at j = 648: u = 19 + 648*32 = 20755, B = 11954962, arrivals 168/95. -/
theorem cell4_arrivals :
    iter 168 11954962 = 1 ∧ iter 95 107594657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11954962 ↔ P 107594657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11954962 ≠ iter k 107594657 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 648: u = 3 + 648*64 = 41475, B = 23889682, arrivals 85/85. -/
theorem cell5_arrivals :
    iter 85 23889682 = 1 ∧ iter 85 215007137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23889682 ↔ P 215007137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 287651. -/
theorem cell5_meet : iter 46 23889682 = iter 46 215007137 := by
  decide +kernel
/-- Cell 6 at j = 648: u = 99 + 648*128 = 83043, B = 47832850, arrivals 124/105. -/
theorem cell6_arrivals :
    iter 124 47832850 = 1 ∧ iter 105 430495649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47832850 ↔ P 430495649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 47832850 ≠ iter k 430495649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 648: u = 35 + 648*256 = 165923, B = 95571730, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 95571730 = 1 ∧ iter 171 860145569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95571730 ↔ P 860145569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9567965. -/
theorem cell7_meet : iter 16 95571730 = iter 16 860145569 := by
  decide +kernel
/-- Cell 8 at j = 648: u = 419 + 648*512 = 332195, B = 191344402, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 191344402 = 1 ∧ iter 115 1722099617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191344402 ↔ P 1722099617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 14367035. -/
theorem cell8_meet : iter 18 191344402 = iter 18 1722099617 := by
  decide +kernel
/-- Cell 9 at j = 648: u = 675 + 648*1024 = 664227, B = 382594834, arrivals 146/146. -/
theorem cell9_arrivals :
    iter 146 382594834 = 1 ∧ iter 146 3443353505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382594834 ↔ P 3443353505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 8079473. -/
theorem cell9_meet : iter 23 382594834 = iter 23 3443353505 := by
  decide +kernel
/-- Cell 10 at j = 648: u = 163 + 648*2048 = 1327267, B = 764505874, arrivals 71/174. -/
theorem cell10_arrivals :
    iter 71 764505874 = 1 ∧ iter 174 6880552865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764505874 ↔ P 6880552865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 764505874 ≠ iter k 6880552865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 648: u = 1187 + 648*4096 = 2655395, B = 1529507602, arrivals 91/91. -/
theorem cell11_arrivals :
    iter 91 1529507602 = 1 ∧ iter 91 13765568417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1529507602 ↔ P 13765568417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 2554940. -/
theorem cell11_meet : iter 33 1529507602 = iter 33 13765568417 := by
  decide +kernel
/-- Cell 12 at j = 648: u = 7331 + 648*8192 = 5315747, B = 3061870354, arrivals 119/149. -/
theorem cell12_arrivals :
    iter 119 3061870354 = 1 ∧ iter 149 27556833185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3061870354 ↔ P 27556833185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 2. -/
theorem cell12_meet : iter 148 3061870354 = iter 148 27556833185 := by
  decide +kernel
/-- Cell 13 at j = 648: u = 3235 + 648*16384 = 10620067, B = 6117158674, arrivals 196/172. -/
theorem cell13_arrivals :
    iter 196 6117158674 = 1 ∧ iter 172 55054428065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6117158674 ↔ P 55054428065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 6117158674 = iter 195 55054428065 := by
  decide +kernel
/-- Cell 14 at j = 648: u = 11427 + 648*32768 = 21245091, B = 12237172498, arrivals 159/159. -/
theorem cell14_arrivals :
    iter 159 12237172498 = 1 ∧ iter 159 110134552481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12237172498 ↔ P 110134552481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 7904. -/
theorem cell14_meet : iter 122 12237172498 = iter 122 110134552481 := by
  decide +kernel
/-- Cell 16 at j = 648: u = 27811 + 648*131072 = 84962467, B = 48938381074, arrivals 153/199. -/
theorem cell16_arrivals :
    iter 153 48938381074 = 1 ∧ iter 199 440445429665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48938381074 ↔ P 440445429665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 198, value 2. -/
theorem cell16_meet : iter 198 48938381074 = iter 198 440445429665 := by
  decide +kernel
/-- Cell 17 at j = 648: u = 224419 + 648*262144 = 170093731, B = 97973989138, arrivals 200/200. -/
theorem cell17_arrivals :
    iter 200 97973989138 = 1 ∧ iter 200 881765902241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97973989138 ↔ P 881765902241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 54, value 13824317. -/
theorem cell17_meet : iter 54 97973989138 = iter 54 881765902241 := by
  decide +kernel
/-- Cell 18 at j = 648: u = 93347 + 648*524288 = 339831971, B = 195743215378, arrivals 201/247. -/
theorem cell18_arrivals :
    iter 201 195743215378 = 1 ∧ iter 247 1761688938401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195743215378 ↔ P 1761688938401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 246, value 2. -/
theorem cell18_meet : iter 246 195743215378 = iter 246 1761688938401 := by
  decide +kernel
/-- Cell 28 at j = 648: u = 409824419 + 648*452984832 = 293943995555, B = 169311741439762, arrivals 244/244. -/
theorem cell28_arrivals :
    iter 244 169311741439762 = 1 ∧ iter 244 1523805672957857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169311741439762 ↔ P 1523805672957857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 174, value 2288. -/
theorem cell28_meet : iter 174 169311741439762 = iter 174 1523805672957857 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 648: [0, 4, 6, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 746578 ≠ iter k 6719201 ∧
    iter k 11954962 ≠ iter k 107594657 ∧
    iter k 47832850 ≠ iter k 430495649 ∧
    iter k 764505874 ≠ iter k 6880552865 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ648

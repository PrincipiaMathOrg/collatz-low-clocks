set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1149.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1149, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1149 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1149.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1149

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










/-- Cell 0 at j = 1149: u = 0 + 1149*2 = 2298, B = 1323730, arrivals 103/195. -/
theorem cell0_arrivals :
    iter 103 1323730 = 1 ∧ iter 195 11913569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1323730 ↔ P 11913569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 194, value 2. -/
theorem cell0_meet : iter 194 1323730 = iter 194 11913569 := by
  decide +kernel
/-- Cell 1 at j = 1149: u = 1 + 1149*4 = 4597, B = 2647954, arrivals 104/142. -/
theorem cell1_arrivals :
    iter 104 2647954 = 1 ∧ iter 142 23831585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2647954 ↔ P 23831585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 2647954 = iter 141 23831585 := by
  decide +kernel
/-- Cell 2 at j = 1149: u = 7 + 1149*8 = 9199, B = 5298706, arrivals 97/143. -/
theorem cell2_arrivals :
    iter 97 5298706 = 1 ∧ iter 143 47688353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5298706 ↔ P 47688353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 5298706 = iter 142 47688353 := by
  decide +kernel
/-- Cell 3 at j = 1149: u = 11 + 1149*16 = 18395, B = 10595602, arrivals 125/144. -/
theorem cell3_arrivals :
    iter 125 10595602 = 1 ∧ iter 144 95360417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10595602 ↔ P 95360417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10595602 ≠ iter k 95360417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1149: u = 19 + 1149*32 = 36787, B = 21189394, arrivals 153/126. -/
theorem cell4_arrivals :
    iter 153 21189394 = 1 ∧ iter 126 190704545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21189394 ↔ P 190704545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21189394 ≠ iter k 190704545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1149: u = 3 + 1149*64 = 73539, B = 42358546, arrivals 135/89. -/
theorem cell5_arrivals :
    iter 135 42358546 = 1 ∧ iter 89 381226913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42358546 ↔ P 381226913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 42358546 = iter 134 381226913 := by
  decide +kernel
/-- Cell 6 at j = 1149: u = 99 + 1149*128 = 147171, B = 84770578, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 84770578 = 1 ∧ iter 120 762935201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84770578 ↔ P 762935201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 5370446. -/
theorem cell6_meet : iter 23 84770578 = iter 23 762935201 := by
  decide +kernel
/-- Cell 7 at j = 1149: u = 35 + 1149*256 = 294179, B = 169447186, arrivals 121/91. -/
theorem cell7_arrivals :
    iter 121 169447186 = 1 ∧ iter 91 1525024673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169447186 ↔ P 1525024673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 120, value 2. -/
theorem cell7_meet : iter 120 169447186 = iter 120 1525024673 := by
  decide +kernel
/-- Cell 8 at j = 1149: u = 419 + 1149*512 = 588707, B = 339095314, arrivals 168/149. -/
theorem cell8_arrivals :
    iter 168 339095314 = 1 ∧ iter 149 3051857825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339095314 ↔ P 3051857825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 339095314 ≠ iter k 3051857825 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1149: u = 675 + 1149*1024 = 1177251, B = 678096658, arrivals 93/131. -/
theorem cell9_arrivals :
    iter 93 678096658 = 1 ∧ iter 131 6102869921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678096658 ↔ P 6102869921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 678096658 = iter 130 6102869921 := by
  decide +kernel
/-- Cell 10 at j = 1149: u = 163 + 1149*2048 = 2353315, B = 1355509522, arrivals 105/197. -/
theorem cell10_arrivals :
    iter 105 1355509522 = 1 ∧ iter 197 12199585697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1355509522 ↔ P 12199585697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 1355509522 = iter 196 12199585697 := by
  decide +kernel
/-- Cell 11 at j = 1149: u = 1187 + 1149*4096 = 4707491, B = 2711514898, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 2711514898 = 1 ∧ iter 198 24403634081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2711514898 ↔ P 24403634081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 29. -/
theorem cell11_meet : iter 185 2711514898 = iter 185 24403634081 := by
  decide +kernel
/-- Cell 12 at j = 1149: u = 7331 + 1149*8192 = 9419939, B = 5425884946, arrivals 107/210. -/
theorem cell12_arrivals :
    iter 107 5425884946 = 1 ∧ iter 210 48832964513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5425884946 ↔ P 48832964513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5425884946 ≠ iter k 48832964513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1149: u = 3235 + 1149*16384 = 18828451, B = 10845187858, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 10845187858 = 1 ∧ iter 124 97606690721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10845187858 ↔ P 97606690721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 9672860. -/
theorem cell13_meet : iter 45 10845187858 = iter 45 97606690721 := by
  decide +kernel
/-- Cell 14 at j = 1149: u = 11427 + 1149*32768 = 37661859, B = 21693230866, arrivals 209/174. -/
theorem cell14_arrivals :
    iter 209 21693230866 = 1 ∧ iter 174 195239077793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21693230866 ↔ P 195239077793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21693230866 ≠ iter k 195239077793 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1149: u = 27811 + 1149*131072 = 150629539, B = 86762614546, arrivals 176/268. -/
theorem cell16_arrivals :
    iter 176 86762614546 = 1 ∧ iter 268 780863530913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86762614546 ↔ P 780863530913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 267, value 2. -/
theorem cell16_meet : iter 267 86762614546 = iter 267 780863530913 := by
  decide +kernel
/-- Cell 17 at j = 1149: u = 224419 + 1149*262144 = 301427875, B = 173622456082, arrivals 158/139. -/
theorem cell17_arrivals :
    iter 158 173622456082 = 1 ∧ iter 139 1562602104737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173622456082 ↔ P 1562602104737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 173622456082 ≠ iter k 1562602104737 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1149: u = 93347 + 1149*524288 = 602500259, B = 347040149266, arrivals 213/140. -/
theorem cell18_arrivals :
    iter 213 347040149266 = 1 ∧ iter 140 3123361343393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347040149266 ↔ P 3123361343393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 347040149266 ≠ iter k 3123361343393 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1149: u = 409824419 + 1149*452984832 = 520889396387, B = 300032292318994, arrivals 145/172. -/
theorem cell28_arrivals :
    iter 145 300032292318994 = 1 ∧ iter 172 2700290630870945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300032292318994 ↔ P 2700290630870945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 300032292318994 ≠ iter k 2700290630870945 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1149: [3, 4, 8, 12, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10595602 ≠ iter k 95360417 ∧
    iter k 21189394 ≠ iter k 190704545 ∧
    iter k 339095314 ≠ iter k 3051857825 ∧
    iter k 5425884946 ≠ iter k 48832964513 ∧
    iter k 21693230866 ≠ iter k 195239077793 ∧
    iter k 173622456082 ≠ iter k 1562602104737 ∧
    iter k 347040149266 ≠ iter k 3123361343393 ∧
    iter k 300032292318994 ≠ iter k 2700290630870945 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1149

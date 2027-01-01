set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4127.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4127, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4127 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4127.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4127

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










/-- Cell 0 at j = 4127: u = 0 + 4127*2 = 8254, B = 4754386, arrivals 116/184. -/
theorem cell0_arrivals :
    iter 116 4754386 = 1 ∧ iter 184 42789473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4754386 ↔ P 42789473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4754386 = iter 183 42789473 := by
  decide +kernel
/-- Cell 1 at j = 4127: u = 1 + 4127*4 = 16509, B = 9509266, arrivals 128/109. -/
theorem cell1_arrivals :
    iter 128 9509266 = 1 ∧ iter 109 85583393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9509266 ↔ P 85583393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9509266 ≠ iter k 85583393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4127: u = 7 + 4127*8 = 33023, B = 19021330, arrivals 156/156. -/
theorem cell2_arrivals :
    iter 156 19021330 = 1 ∧ iter 156 171191969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19021330 ↔ P 171191969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 22, value 803369. -/
theorem cell2_meet : iter 22 19021330 = iter 22 171191969 := by
  decide +kernel
/-- Cell 3 at j = 4127: u = 11 + 4127*16 = 66043, B = 38040850, arrivals 73/130. -/
theorem cell3_arrivals :
    iter 73 38040850 = 1 ∧ iter 130 342367649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38040850 ↔ P 342367649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38040850 ≠ iter k 342367649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4127: u = 19 + 4127*32 = 132083, B = 76079890, arrivals 104/120. -/
theorem cell4_arrivals :
    iter 104 76079890 = 1 ∧ iter 120 684719009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76079890 ↔ P 684719009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 76079890 = iter 119 684719009 := by
  decide +kernel
/-- Cell 5 at j = 4127: u = 3 + 4127*64 = 264131, B = 152139538, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 152139538 = 1 ∧ iter 89 1369255841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152139538 ↔ P 1369255841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 20378. -/
theorem cell5_meet : iter 62 152139538 = iter 62 1369255841 := by
  decide +kernel
/-- Cell 6 at j = 4127: u = 99 + 4127*128 = 528355, B = 304332562, arrivals 160/114. -/
theorem cell6_arrivals :
    iter 160 304332562 = 1 ∧ iter 114 2738993057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304332562 ↔ P 2738993057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 304332562 = iter 159 2738993057 := by
  decide +kernel
/-- Cell 7 at j = 4127: u = 35 + 4127*256 = 1056547, B = 608571154, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 608571154 = 1 ∧ iter 123 5477140385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608571154 ↔ P 5477140385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 137083124. -/
theorem cell7_meet : iter 18 608571154 = iter 18 5477140385 := by
  decide +kernel
/-- Cell 8 at j = 4127: u = 419 + 4127*512 = 2113443, B = 1217343250, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1217343250 = 1 ∧ iter 135 10956089249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217343250 ↔ P 10956089249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 28920746. -/
theorem cell8_meet : iter 26 1217343250 = iter 26 10956089249 := by
  decide +kernel
/-- Cell 9 at j = 4127: u = 675 + 4127*1024 = 4226723, B = 2434592530, arrivals 182/125. -/
theorem cell9_arrivals :
    iter 182 2434592530 = 1 ∧ iter 125 21911332769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2434592530 ↔ P 21911332769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2434592530 ≠ iter k 21911332769 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4127: u = 163 + 4127*2048 = 8452259, B = 4868501266, arrivals 126/126. -/
theorem cell10_arrivals :
    iter 126 4868501266 = 1 ∧ iter 126 43816511393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4868501266 ↔ P 43816511393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 343478. -/
theorem cell10_meet : iter 55 4868501266 = iter 55 43816511393 := by
  decide +kernel
/-- Cell 11 at j = 4127: u = 1187 + 4127*4096 = 16905379, B = 9737498386, arrivals 111/127. -/
theorem cell11_arrivals :
    iter 111 9737498386 = 1 ∧ iter 127 87637485473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9737498386 ↔ P 87637485473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 126, value 2. -/
theorem cell11_meet : iter 126 9737498386 = iter 126 87637485473 := by
  decide +kernel
/-- Cell 12 at j = 4127: u = 7331 + 4127*8192 = 33815715, B = 19477851922, arrivals 166/120. -/
theorem cell12_arrivals :
    iter 166 19477851922 = 1 ∧ iter 120 175300667297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19477851922 ↔ P 175300667297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 19477851922 = iter 165 175300667297 := by
  decide +kernel
/-- Cell 13 at j = 4127: u = 3235 + 4127*16384 = 67620003, B = 38949121810, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 38949121810 = 1 ∧ iter 151 350542096289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38949121810 ↔ P 350542096289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 80, value 1175087. -/
theorem cell13_meet : iter 80 38949121810 = iter 80 350542096289 := by
  decide +kernel
/-- Cell 14 at j = 4127: u = 11427 + 4127*32768 = 135244963, B = 77901098770, arrivals 179/168. -/
theorem cell14_arrivals :
    iter 179 77901098770 = 1 ∧ iter 168 701109888929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77901098770 ↔ P 701109888929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77901098770 ≠ iter k 701109888929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4127: u = 27811 + 4127*131072 = 540961955, B = 311594086162, arrivals 124/227. -/
theorem cell16_arrivals :
    iter 124 311594086162 = 1 ∧ iter 227 2804346775457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311594086162 ↔ P 2804346775457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 311594086162 ≠ iter k 2804346775457 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4127: u = 224419 + 4127*262144 = 1082092707, B = 623285399314, arrivals 133/209. -/
theorem cell17_arrivals :
    iter 133 623285399314 = 1 ∧ iter 209 5609568593825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623285399314 ↔ P 5609568593825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 623285399314 = iter 208 5609568593825 := by
  decide +kernel
/-- Cell 18 at j = 4127: u = 93347 + 4127*524288 = 2163829923, B = 1246366035730, arrivals 102/134. -/
theorem cell18_arrivals :
    iter 102 1246366035730 = 1 ∧ iter 134 11217294321569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1246366035730 ↔ P 11217294321569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 133, value 2. -/
theorem cell18_meet : iter 133 1246366035730 = iter 133 11217294321569 := by
  decide +kernel
/-- Cell 28 at j = 4127: u = 409824419 + 4127*452984832 = 1869878226083, B = 1077049858223890, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 1077049858223890 = 1 ∧ iter 177 9693448724015009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077049858223890 ↔ P 9693448724015009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 16885975520. -/
theorem cell28_meet : iter 54 1077049858223890 = iter 54 9693448724015009 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4127: [1, 3, 9, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9509266 ≠ iter k 85583393 ∧
    iter k 38040850 ≠ iter k 342367649 ∧
    iter k 2434592530 ≠ iter k 21911332769 ∧
    iter k 77901098770 ≠ iter k 701109888929 ∧
    iter k 311594086162 ≠ iter k 2804346775457 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4127

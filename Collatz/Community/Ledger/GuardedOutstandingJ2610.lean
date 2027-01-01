set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2610.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2610, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2610 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2610.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2610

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










/-- Cell 0 at j = 2610: u = 0 + 2610*2 = 5220, B = 3006802, arrivals 147/93. -/
theorem cell0_arrivals :
    iter 147 3006802 = 1 ∧ iter 93 27061217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3006802 ↔ P 27061217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 146, value 2. -/
theorem cell0_meet : iter 146 3006802 = iter 146 27061217 := by
  decide +kernel
/-- Cell 1 at j = 2610: u = 1 + 2610*4 = 10441, B = 6014098, arrivals 94/110. -/
theorem cell1_arrivals :
    iter 94 6014098 = 1 ∧ iter 110 54126881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6014098 ↔ P 54126881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6014098 = iter 109 54126881 := by
  decide +kernel
/-- Cell 2 at j = 2610: u = 7 + 2610*8 = 20887, B = 12030994, arrivals 95/111. -/
theorem cell2_arrivals :
    iter 95 12030994 = 1 ∧ iter 111 108278945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12030994 ↔ P 108278945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 12030994 = iter 110 108278945 := by
  decide +kernel
/-- Cell 3 at j = 2610: u = 11 + 2610*16 = 41771, B = 24060178, arrivals 180/96. -/
theorem cell3_arrivals :
    iter 180 24060178 = 1 ∧ iter 96 216541601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24060178 ↔ P 216541601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 179, value 2. -/
theorem cell3_meet : iter 179 24060178 = iter 179 216541601 := by
  decide +kernel
/-- Cell 4 at j = 2610: u = 19 + 2610*32 = 83539, B = 48118546, arrivals 189/181. -/
theorem cell4_arrivals :
    iter 189 48118546 = 1 ∧ iter 181 433066913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48118546 ↔ P 433066913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 48118546 = iter 188 433066913 := by
  decide +kernel
/-- Cell 5 at j = 2610: u = 3 + 2610*64 = 167043, B = 96216850, arrivals 87/152. -/
theorem cell5_arrivals :
    iter 87 96216850 = 1 ∧ iter 152 865951649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96216850 ↔ P 865951649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 96216850 ≠ iter k 865951649 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2610: u = 99 + 2610*128 = 334179, B = 192487186, arrivals 145/153. -/
theorem cell6_arrivals :
    iter 145 192487186 = 1 ∧ iter 153 1732384673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192487186 ↔ P 1732384673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 152, value 2. -/
theorem cell6_meet : iter 152 192487186 = iter 152 1732384673 := by
  decide +kernel
/-- Cell 7 at j = 2610: u = 35 + 2610*256 = 668195, B = 384880402, arrivals 181/154. -/
theorem cell7_arrivals :
    iter 181 384880402 = 1 ∧ iter 154 3463923617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384880402 ↔ P 3463923617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 384880402 ≠ iter k 3463923617 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2610: u = 419 + 2610*512 = 1336739, B = 769961746, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 769961746 = 1 ∧ iter 101 6929655713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769961746 ↔ P 6929655713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 130077758. -/
theorem cell8_meet : iter 20 769961746 = iter 20 6929655713 := by
  decide +kernel
/-- Cell 9 at j = 2610: u = 675 + 2610*1024 = 2673315, B = 1539829522, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 1539829522 = 1 ∧ iter 118 13858465697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1539829522 ↔ P 13858465697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 72, value 48944. -/
theorem cell9_meet : iter 72 1539829522 = iter 72 13858465697 := by
  decide +kernel
/-- Cell 10 at j = 2610: u = 163 + 2610*2048 = 5345443, B = 3078975250, arrivals 176/119. -/
theorem cell10_arrivals :
    iter 176 3078975250 = 1 ∧ iter 119 27710777249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3078975250 ↔ P 27710777249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3078975250 ≠ iter k 27710777249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2610: u = 1187 + 2610*4096 = 10691747, B = 6158446354, arrivals 158/120. -/
theorem cell11_arrivals :
    iter 158 6158446354 = 1 ∧ iter 120 55426017185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6158446354 ↔ P 55426017185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 157, value 2. -/
theorem cell11_meet : iter 157 6158446354 = iter 157 55426017185 := by
  decide +kernel
/-- Cell 12 at j = 2610: u = 7331 + 2610*8192 = 21388451, B = 12319747858, arrivals 124/89. -/
theorem cell12_arrivals :
    iter 124 12319747858 = 1 ∧ iter 89 110877730721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12319747858 ↔ P 110877730721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12319747858 ≠ iter k 110877730721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2610: u = 3235 + 2610*16384 = 42765475, B = 24632913682, arrivals 122/122. -/
theorem cell13_arrivals :
    iter 122 24632913682 = 1 ∧ iter 122 221696223137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24632913682 ↔ P 221696223137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 8797997. -/
theorem cell13_meet : iter 59 24632913682 = iter 59 221696223137 := by
  decide +kernel
/-- Cell 14 at j = 2610: u = 11427 + 2610*32768 = 85535907, B = 49268682514, arrivals 180/123. -/
theorem cell14_arrivals :
    iter 180 49268682514 = 1 ∧ iter 123 443418142625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49268682514 ↔ P 443418142625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49268682514 ≠ iter k 443418142625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2610: u = 27811 + 2610*131072 = 342125731, B = 197064421138, arrivals 109/209. -/
theorem cell16_arrivals :
    iter 109 197064421138 = 1 ∧ iter 209 1773579790241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197064421138 ↔ P 1773579790241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 197064421138 = iter 208 1773579790241 := by
  decide +kernel
/-- Cell 17 at j = 2610: u = 224419 + 2610*262144 = 684420259, B = 394226069266, arrivals 94/156. -/
theorem cell17_arrivals :
    iter 94 394226069266 = 1 ∧ iter 156 3548034623393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394226069266 ↔ P 3548034623393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 394226069266 = iter 155 3548034623393 := by
  decide +kernel
/-- Cell 18 at j = 2610: u = 93347 + 2610*524288 = 1368485027, B = 788247375634, arrivals 127/192. -/
theorem cell18_arrivals :
    iter 127 788247375634 = 1 ∧ iter 192 7094226380705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788247375634 ↔ P 7094226380705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 788247375634 ≠ iter k 7094226380705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2610: u = 409824419 + 2610*452984832 = 1182700235939, B = 681235335900946, arrivals 235/208. -/
theorem cell28_arrivals :
    iter 235 681235335900946 = 1 ∧ iter 208 6131118023108513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681235335900946 ↔ P 6131118023108513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 681235335900946 ≠ iter k 6131118023108513 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2610: [5, 7, 10, 12, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 96216850 ≠ iter k 865951649 ∧
    iter k 384880402 ≠ iter k 3463923617 ∧
    iter k 3078975250 ≠ iter k 27710777249 ∧
    iter k 12319747858 ≠ iter k 110877730721 ∧
    iter k 49268682514 ≠ iter k 443418142625 ∧
    iter k 788247375634 ≠ iter k 7094226380705 ∧
    iter k 681235335900946 ≠ iter k 6131118023108513 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2610

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3502.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3502, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3502 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3502.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3502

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










/-- Cell 0 at j = 3502: u = 0 + 3502*2 = 7004, B = 4034386, arrivals 84/149. -/
theorem cell0_arrivals :
    iter 84 4034386 = 1 ∧ iter 149 36309473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4034386 ↔ P 36309473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4034386 ≠ iter k 36309473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3502: u = 1 + 3502*4 = 14009, B = 8069266, arrivals 93/161. -/
theorem cell1_arrivals :
    iter 93 8069266 = 1 ∧ iter 161 72623393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8069266 ↔ P 72623393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 8069266 = iter 160 72623393 := by
  decide +kernel
/-- Cell 2 at j = 3502: u = 7 + 3502*8 = 28023, B = 16141330, arrivals 97/124. -/
theorem cell2_arrivals :
    iter 97 16141330 = 1 ∧ iter 124 145271969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16141330 ↔ P 145271969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16141330 ≠ iter k 145271969 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3502: u = 11 + 3502*16 = 56043, B = 32280850, arrivals 144/125. -/
theorem cell3_arrivals :
    iter 144 32280850 = 1 ∧ iter 125 290527649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32280850 ↔ P 290527649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32280850 ≠ iter k 290527649 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3502: u = 19 + 3502*32 = 112083, B = 64559890, arrivals 96/148. -/
theorem cell4_arrivals :
    iter 96 64559890 = 1 ∧ iter 148 581039009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64559890 ↔ P 581039009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 64559890 = iter 147 581039009 := by
  decide +kernel
/-- Cell 5 at j = 3502: u = 3 + 3502*64 = 224131, B = 129099538, arrivals 116/97. -/
theorem cell5_arrivals :
    iter 116 129099538 = 1 ∧ iter 97 1161895841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129099538 ↔ P 1161895841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 129099538 ≠ iter k 1161895841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3502: u = 99 + 3502*128 = 448355, B = 258252562, arrivals 174/128. -/
theorem cell6_arrivals :
    iter 174 258252562 = 1 ∧ iter 128 2324273057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258252562 ↔ P 2324273057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 258252562 = iter 173 2324273057 := by
  decide +kernel
/-- Cell 7 at j = 3502: u = 35 + 3502*256 = 896547, B = 516411154, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 516411154 = 1 ∧ iter 99 4647700385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516411154 ↔ P 4647700385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 38, value 2183537. -/
theorem cell7_meet : iter 38 516411154 = iter 38 4647700385 := by
  decide +kernel
/-- Cell 8 at j = 3502: u = 419 + 3502*512 = 1793443, B = 1033023250, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 1033023250 = 1 ∧ iter 130 9297209249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033023250 ↔ P 9297209249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 116346341. -/
theorem cell8_meet : iter 19 1033023250 = iter 19 9297209249 := by
  decide +kernel
/-- Cell 9 at j = 3502: u = 675 + 3502*1024 = 3586723, B = 2065952530, arrivals 93/93. -/
theorem cell9_arrivals :
    iter 93 2065952530 = 1 ∧ iter 93 18593572769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2065952530 ↔ P 18593572769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 13992473. -/
theorem cell9_meet : iter 50 2065952530 = iter 50 18593572769 := by
  decide +kernel
/-- Cell 10 at j = 3502: u = 163 + 3502*2048 = 7172259, B = 4131221266, arrivals 159/121. -/
theorem cell10_arrivals :
    iter 159 4131221266 = 1 ∧ iter 121 37180991393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4131221266 ↔ P 37180991393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4131221266 = iter 158 37180991393 := by
  decide +kernel
/-- Cell 11 at j = 3502: u = 1187 + 3502*4096 = 14345379, B = 8262938386, arrivals 141/225. -/
theorem cell11_arrivals :
    iter 141 8262938386 = 1 ∧ iter 225 74366445473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8262938386 ↔ P 74366445473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 8262938386 = iter 224 74366445473 := by
  decide +kernel
/-- Cell 12 at j = 3502: u = 7331 + 3502*8192 = 28695715, B = 16528731922, arrivals 107/134. -/
theorem cell12_arrivals :
    iter 107 16528731922 = 1 ∧ iter 134 148758587297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16528731922 ↔ P 148758587297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16528731922 ≠ iter k 148758587297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3502: u = 3235 + 3502*16384 = 57380003, B = 33050881810, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 33050881810 = 1 ∧ iter 143 297457936289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33050881810 ↔ P 297457936289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 745325165. -/
theorem cell13_meet : iter 34 33050881810 = iter 34 297457936289 := by
  decide +kernel
/-- Cell 14 at j = 3502: u = 11427 + 3502*32768 = 114764963, B = 66104618770, arrivals 174/239. -/
theorem cell14_arrivals :
    iter 174 66104618770 = 1 ∧ iter 239 594941568929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66104618770 ↔ P 594941568929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66104618770 ≠ iter k 594941568929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3502: u = 27811 + 3502*131072 = 459041955, B = 264408166162, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 264408166162 = 1 ∧ iter 165 2379673495457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264408166162 ↔ P 2379673495457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 441676028. -/
theorem cell16_meet : iter 33 264408166162 = iter 33 2379673495457 := by
  decide +kernel
/-- Cell 17 at j = 3502: u = 224419 + 3502*262144 = 918252707, B = 528913559314, arrivals 112/166. -/
theorem cell17_arrivals :
    iter 112 528913559314 = 1 ∧ iter 166 4760222033825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528913559314 ↔ P 4760222033825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 165, value 2. -/
theorem cell17_meet : iter 165 528913559314 = iter 165 4760222033825 := by
  decide +kernel
/-- Cell 18 at j = 3502: u = 93347 + 3502*524288 = 1836149923, B = 1057622355730, arrivals 232/232. -/
theorem cell18_arrivals :
    iter 232 1057622355730 = 1 ∧ iter 232 9518601201569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057622355730 ↔ P 9518601201569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 55, value 223848785. -/
theorem cell18_meet : iter 55 1057622355730 = iter 55 9518601201569 := by
  decide +kernel
/-- Cell 28 at j = 3502: u = 409824419 + 3502*452984832 = 1586762706083, B = 913975318703890, arrivals 202/145. -/
theorem cell28_arrivals :
    iter 202 913975318703890 = 1 ∧ iter 145 8225777868335009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913975318703890 ↔ P 8225777868335009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 913975318703890 ≠ iter k 8225777868335009 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3502: [0, 2, 3, 5, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4034386 ≠ iter k 36309473 ∧
    iter k 16141330 ≠ iter k 145271969 ∧
    iter k 32280850 ≠ iter k 290527649 ∧
    iter k 129099538 ≠ iter k 1161895841 ∧
    iter k 16528731922 ≠ iter k 148758587297 ∧
    iter k 66104618770 ≠ iter k 594941568929 ∧
    iter k 913975318703890 ≠ iter k 8225777868335009 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3502

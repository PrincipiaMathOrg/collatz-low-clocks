set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3654.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3654, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3654 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3654.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3654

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










/-- Cell 0 at j = 3654: u = 0 + 3654*2 = 7308, B = 4209490, arrivals 176/176. -/
theorem cell0_arrivals :
    iter 176 4209490 = 1 ∧ iter 176 37885409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4209490 ↔ P 37885409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 400025. -/
theorem cell0_meet : iter 24 4209490 = iter 24 37885409 := by
  decide +kernel
/-- Cell 1 at j = 3654: u = 1 + 3654*4 = 14617, B = 8419474, arrivals 88/131. -/
theorem cell1_arrivals :
    iter 88 8419474 = 1 ∧ iter 131 75775265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8419474 ↔ P 75775265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8419474 ≠ iter k 75775265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3654: u = 7 + 3654*8 = 29239, B = 16841746, arrivals 124/197. -/
theorem cell2_arrivals :
    iter 124 16841746 = 1 ∧ iter 197 151575713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16841746 ↔ P 151575713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16841746 ≠ iter k 151575713 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3654: u = 11 + 3654*16 = 58475, B = 33681682, arrivals 76/160. -/
theorem cell3_arrivals :
    iter 76 33681682 = 1 ∧ iter 160 303135137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33681682 ↔ P 303135137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 33681682 = iter 159 303135137 := by
  decide +kernel
/-- Cell 4 at j = 3654: u = 19 + 3654*32 = 116947, B = 67361554, arrivals 123/91. -/
theorem cell4_arrivals :
    iter 123 67361554 = 1 ∧ iter 91 606253985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67361554 ↔ P 606253985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 67361554 = iter 122 606253985 := by
  decide +kernel
/-- Cell 5 at j = 3654: u = 3 + 3654*64 = 233859, B = 134702866, arrivals 70/154. -/
theorem cell5_arrivals :
    iter 70 134702866 = 1 ∧ iter 154 1212325793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134702866 ↔ P 1212325793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 134702866 = iter 153 1212325793 := by
  decide +kernel
/-- Cell 6 at j = 3654: u = 99 + 3654*128 = 467811, B = 269459218, arrivals 93/144. -/
theorem cell6_arrivals :
    iter 93 269459218 = 1 ∧ iter 144 2425132961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269459218 ↔ P 2425132961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 269459218 ≠ iter k 2425132961 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3654: u = 35 + 3654*256 = 935459, B = 538824466, arrivals 156/118. -/
theorem cell7_arrivals :
    iter 156 538824466 = 1 ∧ iter 118 4849420193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538824466 ↔ P 4849420193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 155, value 2. -/
theorem cell7_meet : iter 155 538824466 = iter 155 4849420193 := by
  decide +kernel
/-- Cell 8 at j = 3654: u = 419 + 3654*512 = 1871267, B = 1077849874, arrivals 146/130. -/
theorem cell8_arrivals :
    iter 146 1077849874 = 1 ∧ iter 130 9700648865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077849874 ↔ P 9700648865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1077849874 = iter 145 9700648865 := by
  decide +kernel
/-- Cell 9 at j = 3654: u = 675 + 3654*1024 = 3742371, B = 2155605778, arrivals 158/128. -/
theorem cell9_arrivals :
    iter 158 2155605778 = 1 ∧ iter 128 19400452001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2155605778 ↔ P 19400452001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 2155605778 = iter 157 19400452001 := by
  decide +kernel
/-- Cell 10 at j = 3654: u = 163 + 3654*2048 = 7483555, B = 4310527762, arrivals 186/181. -/
theorem cell10_arrivals :
    iter 186 4310527762 = 1 ∧ iter 181 38794749857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4310527762 ↔ P 38794749857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4310527762 ≠ iter k 38794749857 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3654: u = 1187 + 3654*4096 = 14967971, B = 8621551378, arrivals 198/141. -/
theorem cell11_arrivals :
    iter 198 8621551378 = 1 ∧ iter 141 77593962401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8621551378 ↔ P 77593962401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8621551378 ≠ iter k 77593962401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3654: u = 7331 + 3654*8192 = 29940899, B = 17245957906, arrivals 99/172. -/
theorem cell12_arrivals :
    iter 99 17245957906 = 1 ∧ iter 172 155213621153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17245957906 ↔ P 155213621153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17245957906 ≠ iter k 155213621153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3654: u = 3235 + 3654*16384 = 59870371, B = 34485333778, arrivals 189/216. -/
theorem cell13_arrivals :
    iter 189 34485333778 = 1 ∧ iter 216 310368004001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34485333778 ↔ P 310368004001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34485333778 ≠ iter k 310368004001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3654: u = 11427 + 3654*32768 = 119745699, B = 68973522706, arrivals 266/163. -/
theorem cell14_arrivals :
    iter 266 68973522706 = 1 ∧ iter 163 620761704353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68973522706 ↔ P 620761704353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68973522706 ≠ iter k 620761704353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3654: u = 27811 + 3654*131072 = 478964899, B = 275883781906, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 275883781906 = 1 ∧ iter 192 2482954037153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275883781906 ↔ P 2482954037153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 388838198. -/
theorem cell16_meet : iter 38 275883781906 = iter 38 2482954037153 := by
  decide +kernel
/-- Cell 17 at j = 3654: u = 224419 + 3654*262144 = 958098595, B = 551864790802, arrivals 104/277. -/
theorem cell17_arrivals :
    iter 104 551864790802 = 1 ∧ iter 277 4966783117217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551864790802 ↔ P 4966783117217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 551864790802 ≠ iter k 4966783117217 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3654: u = 93347 + 3654*524288 = 1915841699, B = 1103524818706, arrivals 121/189. -/
theorem cell18_arrivals :
    iter 121 1103524818706 = 1 ∧ iter 189 9931723368353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103524818706 ↔ P 9931723368353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 1103524818706 = iter 188 9931723368353 := by
  decide +kernel
/-- Cell 28 at j = 3654: u = 409824419 + 3654*452984832 = 1655616400547, B = 953635046715154, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 953635046715154 = 1 ∧ iter 183 8582715420436385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953635046715154 ↔ P 8582715420436385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 124, value 1900808. -/
theorem cell28_meet : iter 124 953635046715154 = iter 124 8582715420436385 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3654: [1, 2, 6, 10, 11, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8419474 ≠ iter k 75775265 ∧
    iter k 16841746 ≠ iter k 151575713 ∧
    iter k 269459218 ≠ iter k 2425132961 ∧
    iter k 4310527762 ≠ iter k 38794749857 ∧
    iter k 8621551378 ≠ iter k 77593962401 ∧
    iter k 17245957906 ≠ iter k 155213621153 ∧
    iter k 34485333778 ≠ iter k 310368004001 ∧
    iter k 68973522706 ≠ iter k 620761704353 ∧
    iter k 551864790802 ≠ iter k 4966783117217 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3654

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3922.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3922, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3922 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3922.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3922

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










/-- Cell 0 at j = 3922: u = 0 + 3922*2 = 7844, B = 4518226, arrivals 108/108. -/
theorem cell0_arrivals :
    iter 108 4518226 = 1 ∧ iter 108 40664033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4518226 ↔ P 40664033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 57314. -/
theorem cell0_meet : iter 38 4518226 = iter 38 40664033 := by
  decide +kernel
/-- Cell 1 at j = 3922: u = 1 + 3922*4 = 15689, B = 9036946, arrivals 166/109. -/
theorem cell1_arrivals :
    iter 166 9036946 = 1 ∧ iter 109 81332513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9036946 ↔ P 81332513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9036946 ≠ iter k 81332513 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3922: u = 7 + 3922*8 = 31383, B = 18076690, arrivals 64/110. -/
theorem cell2_arrivals :
    iter 64 18076690 = 1 ∧ iter 110 162690209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18076690 ↔ P 162690209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 18076690 = iter 109 162690209 := by
  decide +kernel
/-- Cell 3 at j = 3922: u = 11 + 3922*16 = 62763, B = 36151570, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 36151570 = 1 ∧ iter 111 325364129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36151570 ↔ P 325364129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 858863. -/
theorem cell3_meet : iter 26 36151570 = iter 26 325364129 := by
  decide +kernel
/-- Cell 4 at j = 3922: u = 19 + 3922*32 = 125523, B = 72301330, arrivals 112/150. -/
theorem cell4_arrivals :
    iter 112 72301330 = 1 ∧ iter 150 650711969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72301330 ↔ P 650711969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 72301330 = iter 149 650711969 := by
  decide +kernel
/-- Cell 5 at j = 3922: u = 3 + 3922*64 = 251011, B = 144582418, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 144582418 = 1 ∧ iter 132 1301241761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144582418 ↔ P 1301241761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 20609297. -/
theorem cell5_meet : iter 25 144582418 = iter 25 1301241761 := by
  decide +kernel
/-- Cell 6 at j = 3922: u = 99 + 3922*128 = 502115, B = 289218322, arrivals 171/152. -/
theorem cell6_arrivals :
    iter 171 289218322 = 1 ∧ iter 152 2602964897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289218322 ↔ P 2602964897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 289218322 ≠ iter k 2602964897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3922: u = 35 + 3922*256 = 1004067, B = 578342674, arrivals 191/115. -/
theorem cell7_arrivals :
    iter 191 578342674 = 1 ∧ iter 115 5205084065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578342674 ↔ P 5205084065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 190, value 2. -/
theorem cell7_meet : iter 190 578342674 = iter 190 5205084065 := by
  decide +kernel
/-- Cell 8 at j = 3922: u = 419 + 3922*512 = 2008483, B = 1156886290, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1156886290 = 1 ∧ iter 154 10411976609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156886290 ↔ P 10411976609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 195445001. -/
theorem cell8_meet : iter 20 1156886290 = iter 20 10411976609 := by
  decide +kernel
/-- Cell 9 at j = 3922: u = 675 + 3922*1024 = 4016803, B = 2313678610, arrivals 155/117. -/
theorem cell9_arrivals :
    iter 155 2313678610 = 1 ∧ iter 117 20823107489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2313678610 ↔ P 20823107489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2313678610 = iter 154 20823107489 := by
  decide +kernel
/-- Cell 10 at j = 3922: u = 163 + 3922*2048 = 8032419, B = 4626673426, arrivals 110/194. -/
theorem cell10_arrivals :
    iter 110 4626673426 = 1 ∧ iter 194 41640060833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4626673426 ↔ P 41640060833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4626673426 = iter 193 41640060833 := by
  decide +kernel
/-- Cell 11 at j = 3922: u = 1187 + 3922*4096 = 16065699, B = 9253842706, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 9253842706 = 1 ∧ iter 195 83284584353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9253842706 ↔ P 83284584353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 62, value 11154854. -/
theorem cell11_meet : iter 62 9253842706 = iter 62 83284584353 := by
  decide +kernel
/-- Cell 12 at j = 3922: u = 7331 + 3922*8192 = 32136355, B = 18510540562, arrivals 234/158. -/
theorem cell12_arrivals :
    iter 234 18510540562 = 1 ∧ iter 158 166594865057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18510540562 ↔ P 166594865057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 18510540562 = iter 233 166594865057 := by
  decide +kernel
/-- Cell 13 at j = 3922: u = 3235 + 3922*16384 = 64261283, B = 37014499090, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 37014499090 = 1 ∧ iter 159 333130491809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37014499090 ↔ P 333130491809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 144, value 38. -/
theorem cell13_meet : iter 144 37014499090 = iter 144 333130491809 := by
  decide +kernel
/-- Cell 14 at j = 3922: u = 11427 + 3922*32768 = 128527523, B = 74031853330, arrivals 122/263. -/
theorem cell14_arrivals :
    iter 122 74031853330 = 1 ∧ iter 263 666286679969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74031853330 ↔ P 666286679969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74031853330 ≠ iter k 666286679969 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3922: u = 27811 + 3922*131072 = 514092195, B = 296117104402, arrivals 200/200. -/
theorem cell16_arrivals :
    iter 200 296117104402 = 1 ∧ iter 200 2665053939617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296117104402 ↔ P 2665053939617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 39127088. -/
theorem cell16_meet : iter 43 296117104402 = iter 43 2665053939617 := by
  decide +kernel
/-- Cell 17 at j = 3922: u = 224419 + 3922*262144 = 1028353187, B = 592331435794, arrivals 182/247. -/
theorem cell17_arrivals :
    iter 182 592331435794 = 1 ∧ iter 247 5330982922145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592331435794 ↔ P 5330982922145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 592331435794 ≠ iter k 5330982922145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3922: u = 93347 + 3922*524288 = 2056350883, B = 1184458108690, arrivals 164/248. -/
theorem cell18_arrivals :
    iter 164 1184458108690 = 1 ∧ iter 248 10660122978209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184458108690 ↔ P 10660122978209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1184458108690 = iter 247 10660122978209 := by
  decide +kernel
/-- Cell 28 at j = 3922: u = 409824419 + 3922*452984832 = 1777016335523, B = 1023561409261330, arrivals 291/169. -/
theorem cell28_arrivals :
    iter 291 1023561409261330 = 1 ∧ iter 169 9212052683351969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023561409261330 ↔ P 9212052683351969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 290, value 2. -/
theorem cell28_meet : iter 290 1023561409261330 = iter 290 9212052683351969 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3922: [1, 6, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9036946 ≠ iter k 81332513 ∧
    iter k 289218322 ≠ iter k 2602964897 ∧
    iter k 74031853330 ≠ iter k 666286679969 ∧
    iter k 592331435794 ≠ iter k 5330982922145 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3922

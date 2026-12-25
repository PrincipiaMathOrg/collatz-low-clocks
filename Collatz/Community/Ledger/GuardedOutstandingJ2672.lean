set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2672.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2672, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2672 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2672.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2672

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










/-- Cell 0 at j = 2672: u = 0 + 2672*2 = 5344, B = 3078226, arrivals 90/250. -/
theorem cell0_arrivals :
    iter 90 3078226 = 1 ∧ iter 250 27704033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3078226 ↔ P 27704033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 249, value 2. -/
theorem cell0_meet : iter 249 3078226 = iter 249 27704033 := by
  decide +kernel
/-- Cell 1 at j = 2672: u = 1 + 2672*4 = 10689, B = 6156946, arrivals 91/129. -/
theorem cell1_arrivals :
    iter 91 6156946 = 1 ∧ iter 129 55412513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6156946 ↔ P 55412513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 6156946 = iter 128 55412513 := by
  decide +kernel
/-- Cell 2 at j = 2672: u = 7 + 2672*8 = 21383, B = 12316690, arrivals 214/125. -/
theorem cell2_arrivals :
    iter 214 12316690 = 1 ∧ iter 125 110850209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12316690 ↔ P 110850209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12316690 ≠ iter k 110850209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2672: u = 11 + 2672*16 = 42763, B = 24631570, arrivals 77/142. -/
theorem cell3_arrivals :
    iter 77 24631570 = 1 ∧ iter 142 221684129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24631570 ↔ P 221684129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24631570 ≠ iter k 221684129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2672: u = 19 + 2672*32 = 85523, B = 49261330, arrivals 75/116. -/
theorem cell4_arrivals :
    iter 75 49261330 = 1 ∧ iter 116 443351969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49261330 ↔ P 443351969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49261330 ≠ iter k 443351969 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2672: u = 3 + 2672*64 = 171011, B = 98502418, arrivals 114/114. -/
theorem cell5_arrivals :
    iter 114 98502418 = 1 ∧ iter 114 886521761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98502418 ↔ P 886521761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 118739. -/
theorem cell5_meet : iter 62 98502418 = iter 62 886521761 := by
  decide +kernel
/-- Cell 6 at j = 2672: u = 99 + 2672*128 = 342115, B = 197058322, arrivals 218/161. -/
theorem cell6_arrivals :
    iter 218 197058322 = 1 ∧ iter 161 1773524897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197058322 ↔ P 1773524897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 197058322 ≠ iter k 1773524897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2672: u = 35 + 2672*256 = 684067, B = 394022674, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 394022674 = 1 ∧ iter 146 3546204065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394022674 ↔ P 3546204065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39446759. -/
theorem cell7_meet : iter 16 394022674 = iter 16 3546204065 := by
  decide +kernel
/-- Cell 8 at j = 2672: u = 419 + 2672*512 = 1368483, B = 788246290, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 788246290 = 1 ∧ iter 131 7094216609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788246290 ↔ P 7094216609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 59185226. -/
theorem cell8_meet : iter 18 788246290 = iter 18 7094216609 := by
  decide +kernel
/-- Cell 9 at j = 2672: u = 675 + 2672*1024 = 2736803, B = 1576398610, arrivals 80/118. -/
theorem cell9_arrivals :
    iter 80 1576398610 = 1 ∧ iter 118 14187587489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1576398610 ↔ P 14187587489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 117, value 2. -/
theorem cell9_meet : iter 117 1576398610 = iter 117 14187587489 := by
  decide +kernel
/-- Cell 10 at j = 2672: u = 163 + 2672*2048 = 5472419, B = 3152113426, arrivals 165/184. -/
theorem cell10_arrivals :
    iter 165 3152113426 = 1 ∧ iter 184 28369020833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3152113426 ↔ P 28369020833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3152113426 ≠ iter k 28369020833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2672: u = 1187 + 2672*4096 = 10945699, B = 6304722706, arrivals 93/250. -/
theorem cell11_arrivals :
    iter 93 6304722706 = 1 ∧ iter 250 56742504353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6304722706 ↔ P 56742504353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6304722706 ≠ iter k 56742504353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2672: u = 7331 + 2672*8192 = 21896355, B = 12612300562, arrivals 224/189. -/
theorem cell12_arrivals :
    iter 224 12612300562 = 1 ∧ iter 189 113510705057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12612300562 ↔ P 113510705057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12612300562 ≠ iter k 113510705057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2672: u = 3235 + 2672*16384 = 43781283, B = 25218019090, arrivals 168/225. -/
theorem cell13_arrivals :
    iter 168 25218019090 = 1 ∧ iter 225 226962171809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25218019090 ↔ P 226962171809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25218019090 ≠ iter k 226962171809 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2672: u = 11427 + 2672*32768 = 87567523, B = 50438893330, arrivals 96/126. -/
theorem cell14_arrivals :
    iter 96 50438893330 = 1 ∧ iter 126 453950039969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50438893330 ↔ P 453950039969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 125, value 2. -/
theorem cell14_meet : iter 125 50438893330 = iter 125 453950039969 := by
  decide +kernel
/-- Cell 16 at j = 2672: u = 27811 + 2672*131072 = 350252195, B = 201745264402, arrivals 155/228. -/
theorem cell16_arrivals :
    iter 155 201745264402 = 1 ∧ iter 228 1815707379617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201745264402 ↔ P 1815707379617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 201745264402 ≠ iter k 1815707379617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2672: u = 224419 + 2672*262144 = 700673187, B = 403587755794, arrivals 140/140. -/
theorem cell17_arrivals :
    iter 140 403587755794 = 1 ∧ iter 140 3632289802145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403587755794 ↔ P 3632289802145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 48, value 44995160. -/
theorem cell17_meet : iter 48 403587755794 = iter 48 3632289802145 := by
  decide +kernel
/-- Cell 18 at j = 2672: u = 93347 + 2672*524288 = 1400990883, B = 806970748690, arrivals 138/165. -/
theorem cell18_arrivals :
    iter 138 806970748690 = 1 ∧ iter 165 7262736738209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806970748690 ↔ P 7262736738209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 806970748690 ≠ iter k 7262736738209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2672: u = 409824419 + 2672*452984832 = 1210785295523, B = 697412330221330, arrivals 216/235. -/
theorem cell28_arrivals :
    iter 216 697412330221330 = 1 ∧ iter 235 6276710971991969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697412330221330 ↔ P 6276710971991969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 697412330221330 ≠ iter k 6276710971991969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2672: [2, 3, 4, 6, 10, 11, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12316690 ≠ iter k 110850209 ∧
    iter k 24631570 ≠ iter k 221684129 ∧
    iter k 49261330 ≠ iter k 443351969 ∧
    iter k 197058322 ≠ iter k 1773524897 ∧
    iter k 3152113426 ≠ iter k 28369020833 ∧
    iter k 6304722706 ≠ iter k 56742504353 ∧
    iter k 12612300562 ≠ iter k 113510705057 ∧
    iter k 25218019090 ≠ iter k 226962171809 ∧
    iter k 201745264402 ≠ iter k 1815707379617 ∧
    iter k 806970748690 ≠ iter k 7262736738209 ∧
    iter k 697412330221330 ≠ iter k 6276710971991969 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2672

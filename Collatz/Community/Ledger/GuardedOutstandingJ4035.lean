set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4035.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4035, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4035 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4035.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4035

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










/-- Cell 0 at j = 4035: u = 0 + 4035*2 = 8070, B = 4648402, arrivals 108/135. -/
theorem cell0_arrivals :
    iter 108 4648402 = 1 ∧ iter 135 41835617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4648402 ↔ P 41835617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4648402 ≠ iter k 41835617 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4035: u = 1 + 4035*4 = 16141, B = 9297298, arrivals 71/136. -/
theorem cell1_arrivals :
    iter 71 9297298 = 1 ∧ iter 136 83675681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9297298 ↔ P 83675681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9297298 ≠ iter k 83675681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4035: u = 7 + 4035*8 = 32287, B = 18597394, arrivals 110/110. -/
theorem cell2_arrivals :
    iter 110 18597394 = 1 ∧ iter 110 167376545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18597394 ↔ P 167376545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 92, value 101. -/
theorem cell2_meet : iter 92 18597394 = iter 92 167376545 := by
  decide +kernel
/-- Cell 3 at j = 4035: u = 11 + 4035*16 = 64571, B = 37192978, arrivals 130/111. -/
theorem cell3_arrivals :
    iter 130 37192978 = 1 ∧ iter 111 334736801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37192978 ↔ P 334736801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37192978 ≠ iter k 334736801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4035: u = 19 + 4035*32 = 129139, B = 74384146, arrivals 77/188. -/
theorem cell4_arrivals :
    iter 77 74384146 = 1 ∧ iter 188 669457313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74384146 ↔ P 669457313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74384146 ≠ iter k 669457313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4035: u = 3 + 4035*64 = 258243, B = 148748050, arrivals 170/216. -/
theorem cell5_arrivals :
    iter 170 148748050 = 1 ∧ iter 216 1338732449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148748050 ↔ P 1338732449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 215, value 2. -/
theorem cell5_meet : iter 215 148748050 = iter 215 1338732449 := by
  decide +kernel
/-- Cell 6 at j = 4035: u = 99 + 4035*128 = 516579, B = 297549586, arrivals 152/133. -/
theorem cell6_arrivals :
    iter 152 297549586 = 1 ∧ iter 133 2677946273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297549586 ↔ P 2677946273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 297549586 ≠ iter k 2677946273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4035: u = 35 + 4035*256 = 1032995, B = 595005202, arrivals 118/172. -/
theorem cell7_arrivals :
    iter 118 595005202 = 1 ∧ iter 172 5355046817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595005202 ↔ P 5355046817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 595005202 = iter 171 5355046817 := by
  decide +kernel
/-- Cell 8 at j = 4035: u = 419 + 4035*512 = 2066339, B = 1190211346, arrivals 116/135. -/
theorem cell8_arrivals :
    iter 116 1190211346 = 1 ∧ iter 135 10711902113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190211346 ↔ P 10711902113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1190211346 ≠ iter k 10711902113 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4035: u = 675 + 4035*1024 = 4132515, B = 2380328722, arrivals 144/182. -/
theorem cell9_arrivals :
    iter 144 2380328722 = 1 ∧ iter 182 21422958497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2380328722 ↔ P 21422958497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 2380328722 = iter 181 21422958497 := by
  decide +kernel
/-- Cell 10 at j = 4035: u = 163 + 4035*2048 = 8263843, B = 4759973650, arrivals 175/129. -/
theorem cell10_arrivals :
    iter 175 4759973650 = 1 ∧ iter 129 42839762849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4759973650 ↔ P 42839762849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4759973650 = iter 174 42839762849 := by
  decide +kernel
/-- Cell 11 at j = 4035: u = 1187 + 4035*4096 = 16528547, B = 9520443154, arrivals 119/157. -/
theorem cell11_arrivals :
    iter 119 9520443154 = 1 ∧ iter 157 85683988385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9520443154 ↔ P 85683988385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 156, value 2. -/
theorem cell11_meet : iter 156 9520443154 = iter 156 85683988385 := by
  decide +kernel
/-- Cell 12 at j = 4035: u = 7331 + 4035*8192 = 33062051, B = 19043741458, arrivals 185/288. -/
theorem cell12_arrivals :
    iter 185 19043741458 = 1 ∧ iter 288 171393673121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19043741458 ↔ P 171393673121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19043741458 ≠ iter k 171393673121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4035: u = 3235 + 4035*16384 = 66112675, B = 38080900882, arrivals 121/197. -/
theorem cell13_arrivals :
    iter 121 38080900882 = 1 ∧ iter 197 342728107937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38080900882 ↔ P 342728107937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 38080900882 = iter 196 342728107937 := by
  decide +kernel
/-- Cell 14 at j = 4035: u = 11427 + 4035*32768 = 132230307, B = 76164656914, arrivals 179/149. -/
theorem cell14_arrivals :
    iter 179 76164656914 = 1 ∧ iter 149 685481912225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76164656914 ↔ P 685481912225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 76164656914 = iter 178 685481912225 := by
  decide +kernel
/-- Cell 16 at j = 4035: u = 27811 + 4035*131072 = 528903331, B = 304648318738, arrivals 181/200. -/
theorem cell16_arrivals :
    iter 181 304648318738 = 1 ∧ iter 200 2741834868641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304648318738 ↔ P 2741834868641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 304648318738 ≠ iter k 2741834868641 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4035: u = 224419 + 4035*262144 = 1057975459, B = 609393864466, arrivals 144/190. -/
theorem cell17_arrivals :
    iter 144 609393864466 = 1 ∧ iter 190 5484544780193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609393864466 ↔ P 5484544780193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 609393864466 = iter 189 5484544780193 := by
  decide +kernel
/-- Cell 18 at j = 4035: u = 93347 + 4035*524288 = 2115595427, B = 1218582966034, arrivals 107/237. -/
theorem cell18_arrivals :
    iter 107 1218582966034 = 1 ∧ iter 237 10967246694305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218582966034 ↔ P 10967246694305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 236, value 2. -/
theorem cell18_meet : iter 236 1218582966034 = iter 236 10967246694305 := by
  decide +kernel
/-- Cell 28 at j = 4035: u = 409824419 + 4035*452984832 = 1828203621539, B = 1053045286006546, arrivals 131/196. -/
theorem cell28_arrivals :
    iter 131 1053045286006546 = 1 ∧ iter 196 9477407574058913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053045286006546 ↔ P 9477407574058913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1053045286006546 ≠ iter k 9477407574058913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 4035: [0, 1, 3, 4, 6, 8, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4648402 ≠ iter k 41835617 ∧
    iter k 9297298 ≠ iter k 83675681 ∧
    iter k 37192978 ≠ iter k 334736801 ∧
    iter k 74384146 ≠ iter k 669457313 ∧
    iter k 297549586 ≠ iter k 2677946273 ∧
    iter k 1190211346 ≠ iter k 10711902113 ∧
    iter k 19043741458 ≠ iter k 171393673121 ∧
    iter k 304648318738 ≠ iter k 2741834868641 ∧
    iter k 1053045286006546 ≠ iter k 9477407574058913 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4035

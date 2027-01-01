set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 429.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 429, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 429 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 429.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ429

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










/-- Cell 0 at j = 429: u = 0 + 429*2 = 858, B = 494290, arrivals 111/81. -/
theorem cell0_arrivals :
    iter 111 494290 = 1 ∧ iter 81 4448609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494290 ↔ P 4448609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 494290 = iter 110 4448609 := by
  decide +kernel
/-- Cell 1 at j = 429: u = 1 + 429*4 = 1717, B = 989074, arrivals 63/158. -/
theorem cell1_arrivals :
    iter 63 989074 = 1 ∧ iter 158 8901665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989074 ↔ P 8901665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 989074 ≠ iter k 8901665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 429: u = 7 + 429*8 = 3439, B = 1980946, arrivals 121/83. -/
theorem cell2_arrivals :
    iter 121 1980946 = 1 ∧ iter 83 17828513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1980946 ↔ P 17828513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 1980946 = iter 120 17828513 := by
  decide +kernel
/-- Cell 3 at j = 429: u = 11 + 429*16 = 6875, B = 3960082, arrivals 130/111. -/
theorem cell3_arrivals :
    iter 130 3960082 = 1 ∧ iter 111 35640737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3960082 ↔ P 35640737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3960082 ≠ iter k 35640737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 429: u = 19 + 429*32 = 13747, B = 7918354, arrivals 69/69. -/
theorem cell4_arrivals :
    iter 69 7918354 = 1 ∧ iter 69 71265185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7918354 ↔ P 71265185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 4709. -/
theorem cell4_meet : iter 44 7918354 = iter 44 71265185 := by
  decide +kernel
/-- Cell 5 at j = 429: u = 3 + 429*64 = 27459, B = 15816466, arrivals 86/189. -/
theorem cell5_arrivals :
    iter 86 15816466 = 1 ∧ iter 189 142348193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15816466 ↔ P 142348193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 15816466 ≠ iter k 142348193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 429: u = 99 + 429*128 = 55011, B = 31686418, arrivals 87/133. -/
theorem cell6_arrivals :
    iter 87 31686418 = 1 ∧ iter 133 285177761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31686418 ↔ P 285177761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 31686418 = iter 132 285177761 := by
  decide +kernel
/-- Cell 7 at j = 429: u = 35 + 429*256 = 109859, B = 63278866, arrivals 199/118. -/
theorem cell7_arrivals :
    iter 199 63278866 = 1 ∧ iter 118 569509793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63278866 ↔ P 569509793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 63278866 ≠ iter k 569509793 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 429: u = 419 + 429*512 = 220067, B = 126758674, arrivals 89/127. -/
theorem cell8_arrivals :
    iter 89 126758674 = 1 ∧ iter 127 1140828065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126758674 ↔ P 1140828065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 126758674 = iter 126 1140828065 := by
  decide +kernel
/-- Cell 9 at j = 429: u = 675 + 429*1024 = 439971, B = 253423378, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 253423378 = 1 ∧ iter 136 2280810401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253423378 ↔ P 2280810401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 2857457. -/
theorem cell9_meet : iter 35 253423378 = iter 35 2280810401 := by
  decide +kernel
/-- Cell 10 at j = 429: u = 163 + 429*2048 = 878755, B = 506162962, arrivals 91/232. -/
theorem cell10_arrivals :
    iter 91 506162962 = 1 ∧ iter 232 4555466657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506162962 ↔ P 4555466657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 506162962 ≠ iter k 4555466657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 429: u = 1187 + 429*4096 = 1758371, B = 1012821778, arrivals 122/233. -/
theorem cell11_arrivals :
    iter 122 1012821778 = 1 ∧ iter 233 9115396001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1012821778 ↔ P 9115396001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1012821778 ≠ iter k 9115396001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 429: u = 7331 + 429*8192 = 3521699, B = 2028498706, arrivals 139/215. -/
theorem cell12_arrivals :
    iter 139 2028498706 = 1 ∧ iter 215 18256488353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2028498706 ↔ P 18256488353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 2028498706 = iter 214 18256488353 := by
  decide +kernel
/-- Cell 13 at j = 429: u = 3235 + 429*16384 = 7031971, B = 4050415378, arrivals 108/224. -/
theorem cell13_arrivals :
    iter 108 4050415378 = 1 ∧ iter 224 36453738401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4050415378 ↔ P 36453738401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 4050415378 = iter 223 36453738401 := by
  decide +kernel
/-- Cell 14 at j = 429: u = 11427 + 429*32768 = 14068899, B = 8103685906, arrivals 163/125. -/
theorem cell14_arrivals :
    iter 163 8103685906 = 1 ∧ iter 125 72933173153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8103685906 ↔ P 72933173153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 8103685906 = iter 162 72933173153 := by
  decide +kernel
/-- Cell 16 at j = 429: u = 27811 + 429*131072 = 56257699, B = 32404434706, arrivals 154/111. -/
theorem cell16_arrivals :
    iter 154 32404434706 = 1 ∧ iter 111 291639912353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32404434706 ↔ P 291639912353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 32404434706 ≠ iter k 291639912353 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 429: u = 224419 + 429*262144 = 112684195, B = 64906096402, arrivals 98/117. -/
theorem cell17_arrivals :
    iter 98 64906096402 = 1 ∧ iter 117 584154867617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64906096402 ↔ P 584154867617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 64906096402 ≠ iter k 584154867617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 429: u = 93347 + 429*524288 = 225012899, B = 129607429906, arrivals 202/183. -/
theorem cell18_arrivals :
    iter 202 129607429906 = 1 ∧ iter 183 1166466869153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129607429906 ↔ P 1166466869153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 129607429906 ≠ iter k 1166466869153 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 429: u = 409824419 + 429*452984832 = 194740317347, B = 112170422791954, arrivals 150/329. -/
theorem cell28_arrivals :
    iter 150 112170422791954 = 1 ∧ iter 329 1009533805127585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112170422791954 ↔ P 1009533805127585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 112170422791954 ≠ iter k 1009533805127585 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 429: [1, 3, 5, 7, 10, 11, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 989074 ≠ iter k 8901665 ∧
    iter k 3960082 ≠ iter k 35640737 ∧
    iter k 15816466 ≠ iter k 142348193 ∧
    iter k 63278866 ≠ iter k 569509793 ∧
    iter k 506162962 ≠ iter k 4555466657 ∧
    iter k 1012821778 ≠ iter k 9115396001 ∧
    iter k 32404434706 ≠ iter k 291639912353 ∧
    iter k 64906096402 ≠ iter k 584154867617 ∧
    iter k 129607429906 ≠ iter k 1166466869153 ∧
    iter k 112170422791954 ≠ iter k 1009533805127585 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ429

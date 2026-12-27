set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2598.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2598, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2598 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2598.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2598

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










/-- Cell 0 at j = 2598: u = 0 + 2598*2 = 5196, B = 2992978, arrivals 77/101. -/
theorem cell0_arrivals :
    iter 77 2992978 = 1 ∧ iter 101 26936801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2992978 ↔ P 26936801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 2992978 = iter 100 26936801 := by
  decide +kernel
/-- Cell 1 at j = 2598: u = 1 + 2598*4 = 10393, B = 5986450, arrivals 78/78. -/
theorem cell1_arrivals :
    iter 78 5986450 = 1 ∧ iter 78 53878049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5986450 ↔ P 53878049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 66, value 452. -/
theorem cell1_meet : iter 66 5986450 = iter 66 53878049 := by
  decide +kernel
/-- Cell 2 at j = 2598: u = 7 + 2598*8 = 20791, B = 11975698, arrivals 79/252. -/
theorem cell2_arrivals :
    iter 79 11975698 = 1 ∧ iter 252 107781281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11975698 ↔ P 107781281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11975698 ≠ iter k 107781281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2598: u = 11 + 2598*16 = 41579, B = 23949586, arrivals 164/142. -/
theorem cell3_arrivals :
    iter 164 23949586 = 1 ∧ iter 142 215546273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23949586 ↔ P 215546273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 23949586 = iter 163 215546273 := by
  decide +kernel
/-- Cell 4 at j = 2598: u = 19 + 2598*32 = 83155, B = 47897362, arrivals 124/254. -/
theorem cell4_arrivals :
    iter 124 47897362 = 1 ∧ iter 254 431076257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47897362 ↔ P 431076257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 253, value 2. -/
theorem cell4_meet : iter 253 47897362 = iter 253 431076257 := by
  decide +kernel
/-- Cell 5 at j = 2598: u = 3 + 2598*64 = 166275, B = 95774482, arrivals 98/82. -/
theorem cell5_arrivals :
    iter 98 95774482 = 1 ∧ iter 82 861970337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95774482 ↔ P 861970337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 97, value 2. -/
theorem cell5_meet : iter 97 95774482 = iter 97 861970337 := by
  decide +kernel
/-- Cell 6 at j = 2598: u = 99 + 2598*128 = 332643, B = 191602450, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 191602450 = 1 ∧ iter 115 1724422049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191602450 ↔ P 1724422049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 70, value 73082. -/
theorem cell6_meet : iter 70 191602450 = iter 70 1724422049 := by
  decide +kernel
/-- Cell 7 at j = 2598: u = 35 + 2598*256 = 665123, B = 383110930, arrivals 192/84. -/
theorem cell7_arrivals :
    iter 192 383110930 = 1 ∧ iter 84 3447998369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383110930 ↔ P 3447998369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 191, value 2. -/
theorem cell7_meet : iter 191 383110930 = iter 191 3447998369 := by
  decide +kernel
/-- Cell 8 at j = 2598: u = 419 + 2598*512 = 1330595, B = 766422802, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 766422802 = 1 ∧ iter 128 6897805217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766422802 ↔ P 6897805217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 92, value 111116. -/
theorem cell8_meet : iter 92 766422802 = iter 92 6897805217 := by
  decide +kernel
/-- Cell 9 at j = 2598: u = 675 + 2598*1024 = 2661027, B = 1532751634, arrivals 118/129. -/
theorem cell9_arrivals :
    iter 118 1532751634 = 1 ∧ iter 129 13794764705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1532751634 ↔ P 13794764705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1532751634 ≠ iter k 13794764705 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2598: u = 163 + 2598*2048 = 5320867, B = 3064819474, arrivals 168/168. -/
theorem cell10_arrivals :
    iter 168 3064819474 = 1 ∧ iter 168 27583375265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3064819474 ↔ P 27583375265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 87, value 19505. -/
theorem cell10_meet : iter 87 3064819474 = iter 87 27583375265 := by
  decide +kernel
/-- Cell 11 at j = 2598: u = 1187 + 2598*4096 = 10642595, B = 6130134802, arrivals 169/272. -/
theorem cell11_arrivals :
    iter 169 6130134802 = 1 ∧ iter 272 55171213217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6130134802 ↔ P 55171213217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6130134802 ≠ iter k 55171213217 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2598: u = 7331 + 2598*8192 = 21290147, B = 12263124754, arrivals 105/105. -/
theorem cell12_arrivals :
    iter 105 12263124754 = 1 ∧ iter 105 110368122785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12263124754 ↔ P 110368122785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 72, value 14438. -/
theorem cell12_meet : iter 72 12263124754 = iter 72 110368122785 := by
  decide +kernel
/-- Cell 13 at j = 2598: u = 3235 + 2598*16384 = 42568867, B = 24519667474, arrivals 244/263. -/
theorem cell13_arrivals :
    iter 244 24519667474 = 1 ∧ iter 263 220677007265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24519667474 ↔ P 220677007265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24519667474 ≠ iter k 220677007265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2598: u = 11427 + 2598*32768 = 85142691, B = 49042190098, arrivals 123/191. -/
theorem cell14_arrivals :
    iter 123 49042190098 = 1 ∧ iter 191 441379710881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49042190098 ↔ P 441379710881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 49042190098 = iter 190 441379710881 := by
  decide +kernel
/-- Cell 16 at j = 2598: u = 27811 + 2598*131072 = 340552867, B = 196158451474, arrivals 220/177. -/
theorem cell16_arrivals :
    iter 220 196158451474 = 1 ∧ iter 177 1765426063265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196158451474 ↔ P 1765426063265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 196158451474 ≠ iter k 1765426063265 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2598: u = 224419 + 2598*262144 = 681274531, B = 392414129938, arrivals 202/126. -/
theorem cell17_arrivals :
    iter 202 392414129938 = 1 ∧ iter 126 3531727169441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392414129938 ↔ P 3531727169441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 392414129938 = iter 201 3531727169441 := by
  decide +kernel
/-- Cell 18 at j = 2598: u = 93347 + 2598*524288 = 1362193571, B = 784623496978, arrivals 176/176. -/
theorem cell18_arrivals :
    iter 176 784623496978 = 1 ∧ iter 176 7061611472801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784623496978 ↔ P 7061611472801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 3284057. -/
theorem cell18_meet : iter 67 784623496978 = iter 67 7061611472801 := by
  decide +kernel
/-- Cell 28 at j = 2598: u = 409824419 + 2598*452984832 = 1177264417955, B = 678104304742162, arrivals 273/273. -/
theorem cell28_arrivals :
    iter 273 678104304742162 = 1 ∧ iter 273 6102938742679457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678104304742162 ↔ P 6102938742679457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 207, value 47. -/
theorem cell28_meet : iter 207 678104304742162 = iter 207 6102938742679457 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2598: [2, 9, 11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11975698 ≠ iter k 107781281 ∧
    iter k 1532751634 ≠ iter k 13794764705 ∧
    iter k 6130134802 ≠ iter k 55171213217 ∧
    iter k 24519667474 ≠ iter k 220677007265 ∧
    iter k 196158451474 ≠ iter k 1765426063265 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2598

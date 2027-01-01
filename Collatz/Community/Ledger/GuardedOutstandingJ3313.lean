set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3313.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3313, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3313 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3313.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3313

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










/-- Cell 0 at j = 3313: u = 0 + 3313*2 = 6626, B = 3816658, arrivals 141/206. -/
theorem cell0_arrivals :
    iter 141 3816658 = 1 ∧ iter 206 34349921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3816658 ↔ P 34349921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3816658 ≠ iter k 34349921 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3313: u = 1 + 3313*4 = 13253, B = 7633810, arrivals 115/161. -/
theorem cell1_arrivals :
    iter 115 7633810 = 1 ∧ iter 161 68704289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7633810 ↔ P 68704289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 7633810 = iter 160 68704289 := by
  decide +kernel
/-- Cell 2 at j = 3313: u = 7 + 3313*8 = 26511, B = 15270418, arrivals 162/89. -/
theorem cell2_arrivals :
    iter 162 15270418 = 1 ∧ iter 89 137433761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15270418 ↔ P 137433761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15270418 ≠ iter k 137433761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3313: u = 11 + 3313*16 = 53019, B = 30539026, arrivals 117/144. -/
theorem cell3_arrivals :
    iter 117 30539026 = 1 ∧ iter 144 274851233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30539026 ↔ P 274851233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30539026 ≠ iter k 274851233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3313: u = 19 + 3313*32 = 106035, B = 61076242, arrivals 202/172. -/
theorem cell4_arrivals :
    iter 202 61076242 = 1 ∧ iter 172 549686177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61076242 ↔ P 549686177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 201, value 2. -/
theorem cell4_meet : iter 201 61076242 = iter 201 549686177 := by
  decide +kernel
/-- Cell 5 at j = 3313: u = 3 + 3313*64 = 212035, B = 122132242, arrivals 111/249. -/
theorem cell5_arrivals :
    iter 111 122132242 = 1 ∧ iter 249 1099190177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122132242 ↔ P 1099190177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 248, value 2. -/
theorem cell5_meet : iter 248 122132242 = iter 248 1099190177 := by
  decide +kernel
/-- Cell 6 at j = 3313: u = 99 + 3313*128 = 424163, B = 244317970, arrivals 147/166. -/
theorem cell6_arrivals :
    iter 147 244317970 = 1 ∧ iter 166 2198861729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244317970 ↔ P 2198861729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 244317970 ≠ iter k 2198861729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3313: u = 35 + 3313*256 = 848163, B = 488541970, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 488541970 = 1 ∧ iter 167 4396877729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488541970 ↔ P 4396877729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 73364042. -/
theorem cell7_meet : iter 17 488541970 = iter 17 4396877729 := by
  decide +kernel
/-- Cell 8 at j = 3313: u = 419 + 3313*512 = 1696675, B = 977284882, arrivals 214/214. -/
theorem cell8_arrivals :
    iter 214 977284882 = 1 ∧ iter 214 8795563937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977284882 ↔ P 8795563937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 82551521. -/
theorem cell8_meet : iter 21 977284882 = iter 21 8795563937 := by
  decide +kernel
/-- Cell 9 at j = 3313: u = 675 + 3313*1024 = 3393187, B = 1954475794, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1954475794 = 1 ∧ iter 115 17590282145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1954475794 ↔ P 17590282145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 82547552. -/
theorem cell9_meet : iter 22 1954475794 = iter 22 17590282145 := by
  decide +kernel
/-- Cell 10 at j = 3313: u = 163 + 3313*2048 = 6785187, B = 3908267794, arrivals 216/170. -/
theorem cell10_arrivals :
    iter 216 3908267794 = 1 ∧ iter 170 35174410145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3908267794 ↔ P 35174410145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 3908267794 = iter 215 35174410145 := by
  decide +kernel
/-- Cell 11 at j = 3313: u = 1187 + 3313*4096 = 13571235, B = 7817031442, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 7817031442 = 1 ∧ iter 171 70353282977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7817031442 ↔ P 70353282977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 87, value 49754. -/
theorem cell11_meet : iter 87 7817031442 = iter 87 70353282977 := by
  decide +kernel
/-- Cell 12 at j = 3313: u = 7331 + 3313*8192 = 27147427, B = 15636918034, arrivals 99/172. -/
theorem cell12_arrivals :
    iter 99 15636918034 = 1 ∧ iter 172 140732262305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15636918034 ↔ P 140732262305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15636918034 ≠ iter k 140732262305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3313: u = 3235 + 3313*16384 = 54283427, B = 31267254034, arrivals 211/154. -/
theorem cell13_arrivals :
    iter 211 31267254034 = 1 ∧ iter 154 281405286305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31267254034 ↔ P 281405286305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31267254034 ≠ iter k 281405286305 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3313: u = 11427 + 3313*32768 = 108571811, B = 62537363218, arrivals 155/174. -/
theorem cell14_arrivals :
    iter 155 62537363218 = 1 ∧ iter 174 562836268961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62537363218 ↔ P 562836268961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62537363218 ≠ iter k 562836268961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3313: u = 27811 + 3313*131072 = 434269347, B = 250139143954, arrivals 157/260. -/
theorem cell16_arrivals :
    iter 157 250139143954 = 1 ∧ iter 260 2251252295585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250139143954 ↔ P 2251252295585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 250139143954 ≠ iter k 2251252295585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3313: u = 224419 + 3313*262144 = 868707491, B = 500375514898, arrivals 123/299. -/
theorem cell17_arrivals :
    iter 123 500375514898 = 1 ∧ iter 299 4503379634081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500375514898 ↔ P 4503379634081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 298, value 2. -/
theorem cell17_meet : iter 298 500375514898 = iter 298 4503379634081 := by
  decide +kernel
/-- Cell 18 at j = 3313: u = 93347 + 3313*524288 = 1737059491, B = 1000546266898, arrivals 262/224. -/
theorem cell18_arrivals :
    iter 262 1000546266898 = 1 ∧ iter 224 9004916402081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000546266898 ↔ P 9004916402081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 1000546266898 = iter 261 9004916402081 := by
  decide +kernel
/-- Cell 28 at j = 3313: u = 409824419 + 3313*452984832 = 1501148572835, B = 864661577953042, arrivals 202/191. -/
theorem cell28_arrivals :
    iter 202 864661577953042 = 1 ∧ iter 191 7781954201577377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864661577953042 ↔ P 7781954201577377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 864661577953042 ≠ iter k 7781954201577377 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3313: [0, 2, 3, 6, 12, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3816658 ≠ iter k 34349921 ∧
    iter k 15270418 ≠ iter k 137433761 ∧
    iter k 30539026 ≠ iter k 274851233 ∧
    iter k 244317970 ≠ iter k 2198861729 ∧
    iter k 15636918034 ≠ iter k 140732262305 ∧
    iter k 31267254034 ≠ iter k 281405286305 ∧
    iter k 62537363218 ≠ iter k 562836268961 ∧
    iter k 250139143954 ≠ iter k 2251252295585 ∧
    iter k 864661577953042 ≠ iter k 7781954201577377 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3313

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3621.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3621, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3621 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3621.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3621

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










/-- Cell 0 at j = 3621: u = 0 + 3621*2 = 7242, B = 4171474, arrivals 138/130. -/
theorem cell0_arrivals :
    iter 138 4171474 = 1 ∧ iter 130 37543265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4171474 ↔ P 37543265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4171474 = iter 137 37543265 := by
  decide +kernel
/-- Cell 1 at j = 3621: u = 1 + 3621*4 = 14485, B = 8343442, arrivals 58/58. -/
theorem cell1_arrivals :
    iter 58 8343442 = 1 ∧ iter 58 75090977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8343442 ↔ P 75090977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 27875. -/
theorem cell1_meet : iter 32 8343442 = iter 32 75090977 := by
  decide +kernel
/-- Cell 2 at j = 3621: u = 7 + 3621*8 = 28975, B = 16689682, arrivals 113/159. -/
theorem cell2_arrivals :
    iter 113 16689682 = 1 ∧ iter 159 150207137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16689682 ↔ P 150207137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 16689682 = iter 158 150207137 := by
  decide +kernel
/-- Cell 3 at j = 3621: u = 11 + 3621*16 = 57947, B = 33377554, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 33377554 = 1 ∧ iter 95 300397985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33377554 ↔ P 300397985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 14273273. -/
theorem cell3_meet : iter 25 33377554 = iter 25 300397985 := by
  decide +kernel
/-- Cell 4 at j = 3621: u = 19 + 3621*32 = 115891, B = 66753298, arrivals 142/264. -/
theorem cell4_arrivals :
    iter 142 66753298 = 1 ∧ iter 264 600779681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66753298 ↔ P 600779681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 263, value 2. -/
theorem cell4_meet : iter 263 66753298 = iter 263 600779681 := by
  decide +kernel
/-- Cell 5 at j = 3621: u = 3 + 3621*64 = 231747, B = 133486354, arrivals 181/97. -/
theorem cell5_arrivals :
    iter 181 133486354 = 1 ∧ iter 97 1201377185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133486354 ↔ P 1201377185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 133486354 = iter 180 1201377185 := by
  decide +kernel
/-- Cell 6 at j = 3621: u = 99 + 3621*128 = 463587, B = 267026194, arrivals 163/144. -/
theorem cell6_arrivals :
    iter 163 267026194 = 1 ∧ iter 144 2403235745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267026194 ↔ P 2403235745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 267026194 ≠ iter k 2403235745 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3621: u = 35 + 3621*256 = 927011, B = 533958418, arrivals 202/64. -/
theorem cell7_arrivals :
    iter 202 533958418 = 1 ∧ iter 64 4805625761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533958418 ↔ P 4805625761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 201, value 2. -/
theorem cell7_meet : iter 201 533958418 = iter 201 4805625761 := by
  decide +kernel
/-- Cell 8 at j = 3621: u = 419 + 3621*512 = 1854371, B = 1068117778, arrivals 146/203. -/
theorem cell8_arrivals :
    iter 146 1068117778 = 1 ∧ iter 203 9613060001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1068117778 ↔ P 9613060001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1068117778 ≠ iter k 9613060001 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3621: u = 675 + 3621*1024 = 3708579, B = 2136141586, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 2136141586 = 1 ∧ iter 128 19225274273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2136141586 ↔ P 19225274273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 33491. -/
theorem cell9_meet : iter 54 2136141586 = iter 54 19225274273 := by
  decide +kernel
/-- Cell 10 at j = 3621: u = 163 + 3621*2048 = 7415971, B = 4271599378, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 4271599378 = 1 ∧ iter 148 38444394401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4271599378 ↔ P 38444394401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 71, value 2443817. -/
theorem cell10_meet : iter 71 4271599378 = iter 71 38444394401 := by
  decide +kernel
/-- Cell 11 at j = 3621: u = 1187 + 3621*4096 = 14832803, B = 8543694610, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 8543694610 = 1 ∧ iter 149 76893251489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8543694610 ↔ P 76893251489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 85629998. -/
theorem cell11_meet : iter 32 8543694610 = iter 32 76893251489 := by
  decide +kernel
/-- Cell 12 at j = 3621: u = 7331 + 3621*8192 = 29670563, B = 17090244370, arrivals 169/207. -/
theorem cell12_arrivals :
    iter 169 17090244370 = 1 ∧ iter 207 153812199329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17090244370 ↔ P 153812199329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 17090244370 = iter 206 153812199329 := by
  decide +kernel
/-- Cell 13 at j = 3621: u = 3235 + 3621*16384 = 59329699, B = 34173906706, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 34173906706 = 1 ∧ iter 189 307565160353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34173906706 ↔ P 307565160353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 443. -/
theorem cell13_meet : iter 153 34173906706 = iter 153 307565160353 := by
  decide +kernel
/-- Cell 14 at j = 3621: u = 11427 + 3621*32768 = 118664355, B = 68350668562, arrivals 190/152. -/
theorem cell14_arrivals :
    iter 190 68350668562 = 1 ∧ iter 152 615156017057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68350668562 ↔ P 615156017057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 68350668562 = iter 189 615156017057 := by
  decide +kernel
/-- Cell 16 at j = 3621: u = 27811 + 3621*131072 = 474639523, B = 273392365330, arrivals 230/230. -/
theorem cell16_arrivals :
    iter 230 273392365330 = 1 ∧ iter 230 2460531287969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273392365330 ↔ P 2460531287969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 678098. -/
theorem cell16_meet : iter 63 273392365330 = iter 63 2460531287969 := by
  decide +kernel
/-- Cell 17 at j = 3621: u = 224419 + 3621*262144 = 949447843, B = 546881957650, arrivals 166/239. -/
theorem cell17_arrivals :
    iter 166 546881957650 = 1 ∧ iter 239 4921937618849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546881957650 ↔ P 4921937618849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 546881957650 ≠ iter k 4921937618849 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3621: u = 93347 + 3621*524288 = 1898540195, B = 1093559152402, arrivals 156/316. -/
theorem cell18_arrivals :
    iter 156 1093559152402 = 1 ∧ iter 316 9842032371617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093559152402 ↔ P 9842032371617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 315, value 2. -/
theorem cell18_meet : iter 315 1093559152402 = iter 315 9842032371617 := by
  decide +kernel
/-- Cell 28 at j = 3621: u = 409824419 + 3621*452984832 = 1640667901091, B = 945024711028498, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 945024711028498 = 1 ∧ iter 210 8505222399256481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945024711028498 ↔ P 8505222399256481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 26339709782. -/
theorem cell28_meet : iter 50 945024711028498 = iter 50 8505222399256481 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3621: [6, 8, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 267026194 ≠ iter k 2403235745 ∧
    iter k 1068117778 ≠ iter k 9613060001 ∧
    iter k 546881957650 ≠ iter k 4921937618849 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3621

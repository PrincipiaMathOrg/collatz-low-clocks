set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3350.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3350, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3350 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3350.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3350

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










/-- Cell 0 at j = 3350: u = 0 + 3350*2 = 6700, B = 3859282, arrivals 122/179. -/
theorem cell0_arrivals :
    iter 122 3859282 = 1 ∧ iter 179 34733537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3859282 ↔ P 34733537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3859282 ≠ iter k 34733537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3350: u = 1 + 3350*4 = 13401, B = 7719058, arrivals 69/69. -/
theorem cell1_arrivals :
    iter 69 7719058 = 1 ∧ iter 69 69471521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7719058 ↔ P 69471521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 772778. -/
theorem cell1_meet : iter 16 7719058 = iter 16 69471521 := by
  decide +kernel
/-- Cell 2 at j = 3350: u = 7 + 3350*8 = 26807, B = 15440914, arrivals 143/162. -/
theorem cell2_arrivals :
    iter 143 15440914 = 1 ∧ iter 162 138968225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15440914 ↔ P 138968225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15440914 ≠ iter k 138968225 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3350: u = 11 + 3350*16 = 53611, B = 30880018, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 30880018 = 1 ∧ iter 87 277920161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30880018 ↔ P 277920161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 20657. -/
theorem cell3_meet : iter 47 30880018 = iter 47 277920161 := by
  decide +kernel
/-- Cell 4 at j = 3350: u = 19 + 3350*32 = 107219, B = 61758226, arrivals 56/183. -/
theorem cell4_arrivals :
    iter 56 61758226 = 1 ∧ iter 183 555824033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61758226 ↔ P 555824033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61758226 ≠ iter k 555824033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3350: u = 3 + 3350*64 = 214403, B = 123496210, arrivals 57/111. -/
theorem cell5_arrivals :
    iter 57 123496210 = 1 ∧ iter 111 1111465889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123496210 ↔ P 1111465889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 110, value 2. -/
theorem cell5_meet : iter 110 123496210 = iter 110 1111465889 := by
  decide +kernel
/-- Cell 6 at j = 3350: u = 99 + 3350*128 = 428899, B = 247045906, arrivals 90/212. -/
theorem cell6_arrivals :
    iter 90 247045906 = 1 ∧ iter 212 2223413153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247045906 ↔ P 2223413153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 247045906 = iter 211 2223413153 := by
  decide +kernel
/-- Cell 7 at j = 3350: u = 35 + 3350*256 = 857635, B = 493997842, arrivals 129/59. -/
theorem cell7_arrivals :
    iter 129 493997842 = 1 ∧ iter 59 4445980577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493997842 ↔ P 4445980577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 128, value 2. -/
theorem cell7_meet : iter 128 493997842 = iter 128 4445980577 := by
  decide +kernel
/-- Cell 8 at j = 3350: u = 419 + 3350*512 = 1715619, B = 988196626, arrivals 92/130. -/
theorem cell8_arrivals :
    iter 92 988196626 = 1 ∧ iter 130 8893769633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988196626 ↔ P 8893769633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 988196626 = iter 129 8893769633 := by
  decide +kernel
/-- Cell 9 at j = 3350: u = 675 + 3350*1024 = 3431075, B = 1976299282, arrivals 115/188. -/
theorem cell9_arrivals :
    iter 115 1976299282 = 1 ∧ iter 188 17786693537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1976299282 ↔ P 17786693537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1976299282 ≠ iter k 17786693537 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3350: u = 163 + 3350*2048 = 6860963, B = 3951914770, arrivals 94/162. -/
theorem cell10_arrivals :
    iter 94 3951914770 = 1 ∧ iter 162 35567232929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3951914770 ↔ P 35567232929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3951914770 = iter 161 35567232929 := by
  decide +kernel
/-- Cell 11 at j = 3350: u = 1187 + 3350*4096 = 13722787, B = 7904325394, arrivals 95/179. -/
theorem cell11_arrivals :
    iter 95 7904325394 = 1 ∧ iter 179 71138928545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7904325394 ↔ P 71138928545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 7904325394 = iter 178 71138928545 := by
  decide +kernel
/-- Cell 12 at j = 3350: u = 7331 + 3350*8192 = 27450531, B = 15811505938, arrivals 134/237. -/
theorem cell12_arrivals :
    iter 134 15811505938 = 1 ∧ iter 237 142303553441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15811505938 ↔ P 142303553441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15811505938 ≠ iter k 142303553441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3350: u = 3235 + 3350*16384 = 54889635, B = 31616429842, arrivals 119/230. -/
theorem cell13_arrivals :
    iter 119 31616429842 = 1 ∧ iter 230 284547868577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31616429842 ↔ P 284547868577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31616429842 ≠ iter k 284547868577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3350: u = 11427 + 3350*32768 = 109784227, B = 63235714834, arrivals 136/201. -/
theorem cell14_arrivals :
    iter 136 63235714834 = 1 ∧ iter 201 569121433505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63235714834 ↔ P 569121433505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63235714834 ≠ iter k 569121433505 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3350: u = 27811 + 3350*131072 = 439119011, B = 252932550418, arrivals 122/138. -/
theorem cell16_arrivals :
    iter 122 252932550418 = 1 ∧ iter 138 2276392953761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252932550418 ↔ P 2276392953761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 137, value 2. -/
theorem cell16_meet : iter 137 252932550418 = iter 137 2276392953761 := by
  decide +kernel
/-- Cell 17 at j = 3350: u = 224419 + 3350*262144 = 878406819, B = 505962327826, arrivals 223/223. -/
theorem cell17_arrivals :
    iter 223 505962327826 = 1 ∧ iter 223 4553660950433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505962327826 ↔ P 4553660950433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 38. -/
theorem cell17_meet : iter 208 505962327826 = iter 208 4553660950433 := by
  decide +kernel
/-- Cell 18 at j = 3350: u = 93347 + 3350*524288 = 1756458147, B = 1011719892754, arrivals 243/197. -/
theorem cell18_arrivals :
    iter 243 1011719892754 = 1 ∧ iter 197 9105479034785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011719892754 ↔ P 9105479034785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 242, value 2. -/
theorem cell18_meet : iter 242 1011719892754 = iter 242 9105479034785 := by
  decide +kernel
/-- Cell 28 at j = 3350: u = 409824419 + 3350*452984832 = 1517909011619, B = 874315590692626, arrivals 183/191. -/
theorem cell28_arrivals :
    iter 183 874315590692626 = 1 ∧ iter 191 7868840316233633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874315590692626 ↔ P 7868840316233633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 874315590692626 = iter 190 7868840316233633 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3350: [0, 2, 4, 9, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3859282 ≠ iter k 34733537 ∧
    iter k 15440914 ≠ iter k 138968225 ∧
    iter k 61758226 ≠ iter k 555824033 ∧
    iter k 1976299282 ≠ iter k 17786693537 ∧
    iter k 15811505938 ≠ iter k 142303553441 ∧
    iter k 31616429842 ≠ iter k 284547868577 ∧
    iter k 63235714834 ≠ iter k 569121433505 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3350

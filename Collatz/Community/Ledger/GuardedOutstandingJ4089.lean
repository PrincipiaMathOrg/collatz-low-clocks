set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4089.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4089, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4089 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4089.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4089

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










/-- Cell 0 at j = 4089: u = 0 + 4089*2 = 8178, B = 4710610, arrivals 100/89. -/
theorem cell0_arrivals :
    iter 100 4710610 = 1 ∧ iter 89 42395489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4710610 ↔ P 42395489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4710610 ≠ iter k 42395489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4089: u = 1 + 4089*4 = 16357, B = 9421714, arrivals 55/90. -/
theorem cell1_arrivals :
    iter 55 9421714 = 1 ∧ iter 90 84795425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9421714 ↔ P 84795425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9421714 ≠ iter k 84795425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4089: u = 7 + 4089*8 = 32719, B = 18846226, arrivals 91/194. -/
theorem cell2_arrivals :
    iter 91 18846226 = 1 ∧ iter 194 169616033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18846226 ↔ P 169616033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18846226 ≠ iter k 169616033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4089: u = 11 + 4089*16 = 65435, B = 37690642, arrivals 157/195. -/
theorem cell3_arrivals :
    iter 157 37690642 = 1 ∧ iter 195 339215777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37690642 ↔ P 339215777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 37690642 = iter 194 339215777 := by
  decide +kernel
/-- Cell 4 at j = 4089: u = 19 + 4089*32 = 130867, B = 75379474, arrivals 96/150. -/
theorem cell4_arrivals :
    iter 96 75379474 = 1 ∧ iter 150 678415265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75379474 ↔ P 678415265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 75379474 = iter 149 678415265 := by
  decide +kernel
/-- Cell 5 at j = 4089: u = 3 + 4089*64 = 261699, B = 150738706, arrivals 97/94. -/
theorem cell5_arrivals :
    iter 97 150738706 = 1 ∧ iter 94 1356648353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150738706 ↔ P 1356648353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 150738706 ≠ iter k 1356648353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4089: u = 99 + 4089*128 = 523491, B = 301530898, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 301530898 = 1 ∧ iter 152 2713778081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301530898 ↔ P 2713778081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 33960530. -/
theorem cell6_meet : iter 19 301530898 = iter 19 2713778081 := by
  decide +kernel
/-- Cell 7 at j = 4089: u = 35 + 4089*256 = 1046819, B = 602967826, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 602967826 = 1 ∧ iter 96 5426710433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602967826 ↔ P 5426710433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 90547301. -/
theorem cell7_meet : iter 17 602967826 = iter 17 5426710433 := by
  decide +kernel
/-- Cell 8 at j = 4089: u = 419 + 4089*512 = 2093987, B = 1206136594, arrivals 97/173. -/
theorem cell8_arrivals :
    iter 97 1206136594 = 1 ∧ iter 173 10855229345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1206136594 ↔ P 10855229345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 1206136594 = iter 172 10855229345 := by
  decide +kernel
/-- Cell 9 at j = 4089: u = 675 + 4089*1024 = 4187811, B = 2412179218, arrivals 163/174. -/
theorem cell9_arrivals :
    iter 163 2412179218 = 1 ∧ iter 174 21709612961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2412179218 ↔ P 21709612961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2412179218 ≠ iter k 21709612961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4089: u = 163 + 4089*2048 = 8374435, B = 4823674642, arrivals 262/240. -/
theorem cell10_arrivals :
    iter 262 4823674642 = 1 ∧ iter 240 43413071777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4823674642 ↔ P 43413071777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 261, value 2. -/
theorem cell10_meet : iter 261 4823674642 = iter 261 43413071777 := by
  decide +kernel
/-- Cell 11 at j = 4089: u = 1187 + 4089*4096 = 16749731, B = 9647845138, arrivals 165/165. -/
theorem cell11_arrivals :
    iter 165 9647845138 = 1 ∧ iter 165 86830606241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9647845138 ↔ P 86830606241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 152804270. -/
theorem cell11_meet : iter 25 9647845138 = iter 25 86830606241 := by
  decide +kernel
/-- Cell 12 at j = 4089: u = 7331 + 4089*8192 = 33504419, B = 19298545426, arrivals 177/215. -/
theorem cell12_arrivals :
    iter 177 19298545426 = 1 ∧ iter 215 173686908833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19298545426 ↔ P 173686908833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 19298545426 = iter 214 173686908833 := by
  decide +kernel
/-- Cell 13 at j = 4089: u = 3235 + 4089*16384 = 66997411, B = 38590508818, arrivals 113/129. -/
theorem cell13_arrivals :
    iter 113 38590508818 = 1 ∧ iter 129 347314579361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38590508818 ↔ P 347314579361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 128, value 2. -/
theorem cell13_meet : iter 128 38590508818 = iter 128 347314579361 := by
  decide +kernel
/-- Cell 14 at j = 4089: u = 11427 + 4089*32768 = 133999779, B = 77183872786, arrivals 206/252. -/
theorem cell14_arrivals :
    iter 206 77183872786 = 1 ∧ iter 252 694654855073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77183872786 ↔ P 694654855073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 251, value 2. -/
theorem cell14_meet : iter 251 77183872786 = iter 251 694654855073 := by
  decide +kernel
/-- Cell 16 at j = 4089: u = 27811 + 4089*131072 = 535981219, B = 308725182226, arrivals 143/208. -/
theorem cell16_arrivals :
    iter 143 308725182226 = 1 ∧ iter 208 2778526640033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308725182226 ↔ P 2778526640033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 308725182226 ≠ iter k 2778526640033 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4089: u = 224419 + 4089*262144 = 1072131235, B = 617547591442, arrivals 182/190. -/
theorem cell17_arrivals :
    iter 182 617547591442 = 1 ∧ iter 190 5557928322977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617547591442 ↔ P 5557928322977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 617547591442 = iter 189 5557928322977 := by
  decide +kernel
/-- Cell 18 at j = 4089: u = 93347 + 4089*524288 = 2143906979, B = 1234890419986, arrivals 183/210. -/
theorem cell18_arrivals :
    iter 183 1234890419986 = 1 ∧ iter 210 11114013779873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234890419986 ↔ P 11114013779873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1234890419986 ≠ iter k 11114013779873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4089: u = 409824419 + 4089*452984832 = 1852664802467, B = 1067134926221074, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 1067134926221074 = 1 ∧ iter 188 9604214335989665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067134926221074 ↔ P 9604214335989665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 17625578222. -/
theorem cell28_meet : iter 46 1067134926221074 = iter 46 9604214335989665 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4089: [0, 1, 2, 5, 9, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4710610 ≠ iter k 42395489 ∧
    iter k 9421714 ≠ iter k 84795425 ∧
    iter k 18846226 ≠ iter k 169616033 ∧
    iter k 150738706 ≠ iter k 1356648353 ∧
    iter k 2412179218 ≠ iter k 21709612961 ∧
    iter k 308725182226 ≠ iter k 2778526640033 ∧
    iter k 1234890419986 ≠ iter k 11114013779873 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4089

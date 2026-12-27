set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2274.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2274, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2274 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2274.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2274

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










/-- Cell 0 at j = 2274: u = 0 + 2274*2 = 4548, B = 2619730, arrivals 123/169. -/
theorem cell0_arrivals :
    iter 123 2619730 = 1 ∧ iter 169 23577569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2619730 ↔ P 23577569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2619730 = iter 168 23577569 := by
  decide +kernel
/-- Cell 1 at j = 2274: u = 1 + 2274*4 = 9097, B = 5239954, arrivals 97/162. -/
theorem cell1_arrivals :
    iter 97 5239954 = 1 ∧ iter 162 47159585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5239954 ↔ P 47159585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5239954 ≠ iter k 47159585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2274: u = 7 + 2274*8 = 18199, B = 10482706, arrivals 87/106. -/
theorem cell2_arrivals :
    iter 87 10482706 = 1 ∧ iter 106 94344353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10482706 ↔ P 94344353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10482706 ≠ iter k 94344353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2274: u = 11 + 2274*16 = 36395, B = 20963602, arrivals 164/248. -/
theorem cell3_arrivals :
    iter 164 20963602 = 1 ∧ iter 248 188672417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20963602 ↔ P 188672417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 247, value 2. -/
theorem cell3_meet : iter 247 20963602 = iter 247 188672417 := by
  decide +kernel
/-- Cell 4 at j = 2274: u = 19 + 2274*32 = 72787, B = 41925394, arrivals 89/73. -/
theorem cell4_arrivals :
    iter 89 41925394 = 1 ∧ iter 73 377328545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41925394 ↔ P 377328545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 88, value 2. -/
theorem cell4_meet : iter 88 41925394 = iter 88 377328545 := by
  decide +kernel
/-- Cell 5 at j = 2274: u = 3 + 2274*64 = 145539, B = 83830546, arrivals 166/166. -/
theorem cell5_arrivals :
    iter 166 83830546 = 1 ∧ iter 166 754474913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83830546 ↔ P 754474913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 1991585. -/
theorem cell5_meet : iter 26 83830546 = iter 26 754474913 := by
  decide +kernel
/-- Cell 6 at j = 2274: u = 99 + 2274*128 = 291171, B = 167714578, arrivals 175/194. -/
theorem cell6_arrivals :
    iter 175 167714578 = 1 ∧ iter 194 1509431201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167714578 ↔ P 1509431201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 167714578 ≠ iter k 1509431201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2274: u = 35 + 2274*256 = 582179, B = 335335186, arrivals 130/214. -/
theorem cell7_arrivals :
    iter 130 335335186 = 1 ∧ iter 214 3018016673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335335186 ↔ P 3018016673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 213, value 2. -/
theorem cell7_meet : iter 213 335335186 = iter 213 3018016673 := by
  decide +kernel
/-- Cell 8 at j = 2274: u = 419 + 2274*512 = 1164707, B = 670871314, arrivals 142/93. -/
theorem cell8_arrivals :
    iter 142 670871314 = 1 ∧ iter 93 6037841825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670871314 ↔ P 6037841825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 670871314 ≠ iter k 6037841825 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2274: u = 675 + 2274*1024 = 2329251, B = 1341648658, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 1341648658 = 1 ∧ iter 143 12074837921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1341648658 ↔ P 12074837921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 19145936. -/
theorem cell9_meet : iter 41 1341648658 = iter 41 12074837921 := by
  decide +kernel
/-- Cell 10 at j = 2274: u = 163 + 2274*2048 = 4657315, B = 2682613522, arrivals 133/179. -/
theorem cell10_arrivals :
    iter 133 2682613522 = 1 ∧ iter 179 24143521697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2682613522 ↔ P 24143521697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2682613522 = iter 178 24143521697 := by
  decide +kernel
/-- Cell 11 at j = 2274: u = 1187 + 2274*4096 = 9315491, B = 5365722898, arrivals 199/218. -/
theorem cell11_arrivals :
    iter 199 5365722898 = 1 ∧ iter 218 48291506081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5365722898 ↔ P 48291506081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5365722898 ≠ iter k 48291506081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2274: u = 7331 + 2274*8192 = 18635939, B = 10734300946, arrivals 127/127. -/
theorem cell12_arrivals :
    iter 127 10734300946 = 1 ∧ iter 127 96608708513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10734300946 ↔ P 96608708513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 6382640. -/
theorem cell12_meet : iter 44 10734300946 = iter 44 96608708513 := by
  decide +kernel
/-- Cell 13 at j = 2274: u = 3235 + 2274*16384 = 37260451, B = 21462019858, arrivals 117/201. -/
theorem cell13_arrivals :
    iter 117 21462019858 = 1 ∧ iter 201 193158178721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21462019858 ↔ P 193158178721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21462019858 = iter 200 193158178721 := by
  decide +kernel
/-- Cell 14 at j = 2274: u = 11427 + 2274*32768 = 74525859, B = 42926894866, arrivals 148/202. -/
theorem cell14_arrivals :
    iter 148 42926894866 = 1 ∧ iter 202 386342053793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42926894866 ↔ P 386342053793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 42926894866 = iter 201 386342053793 := by
  decide +kernel
/-- Cell 16 at j = 2274: u = 27811 + 2274*131072 = 298085539, B = 171697270546, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 171697270546 = 1 ∧ iter 185 1545275434913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171697270546 ↔ P 1545275434913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 382411631. -/
theorem cell16_meet : iter 31 171697270546 = iter 31 1545275434913 := by
  decide +kernel
/-- Cell 17 at j = 2274: u = 224419 + 2274*262144 = 596339875, B = 343491768082, arrivals 178/262. -/
theorem cell17_arrivals :
    iter 178 343491768082 = 1 ∧ iter 262 3091425912737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343491768082 ↔ P 3091425912737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 261, value 2. -/
theorem cell17_meet : iter 261 343491768082 = iter 261 3091425912737 := by
  decide +kernel
/-- Cell 18 at j = 2274: u = 93347 + 2274*524288 = 1192324259, B = 686778773266, arrivals 187/187. -/
theorem cell18_arrivals :
    iter 187 686778773266 = 1 ∧ iter 187 6181008959393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686778773266 ↔ P 6181008959393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 100, value 129647. -/
theorem cell18_meet : iter 100 686778773266 = iter 100 6181008959393 := by
  decide +kernel
/-- Cell 28 at j = 2274: u = 409824419 + 2274*452984832 = 1030497332387, B = 593566463454994, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 593566463454994 = 1 ∧ iter 206 5342098171094945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593566463454994 ↔ P 5342098171094945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 61, value 53000169851. -/
theorem cell28_meet : iter 61 593566463454994 = iter 61 5342098171094945 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2274: [1, 2, 6, 8, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5239954 ≠ iter k 47159585 ∧
    iter k 10482706 ≠ iter k 94344353 ∧
    iter k 167714578 ≠ iter k 1509431201 ∧
    iter k 670871314 ≠ iter k 6037841825 ∧
    iter k 5365722898 ≠ iter k 48291506081 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2274

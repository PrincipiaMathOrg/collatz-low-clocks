set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2106.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2106, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2106 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2106.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2106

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










/-- Cell 0 at j = 2106: u = 0 + 2106*2 = 4212, B = 2426194, arrivals 115/145. -/
theorem cell0_arrivals :
    iter 115 2426194 = 1 ∧ iter 145 21835745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2426194 ↔ P 21835745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 2426194 = iter 144 21835745 := by
  decide +kernel
/-- Cell 1 at j = 2106: u = 1 + 2106*4 = 8425, B = 4852882, arrivals 108/108. -/
theorem cell1_arrivals :
    iter 108 4852882 = 1 ∧ iter 108 43675937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4852882 ↔ P 43675937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 409925. -/
theorem cell1_meet : iter 21 4852882 = iter 21 43675937 := by
  decide +kernel
/-- Cell 2 at j = 2106: u = 7 + 2106*8 = 16855, B = 9708562, arrivals 136/182. -/
theorem cell2_arrivals :
    iter 136 9708562 = 1 ∧ iter 182 87377057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9708562 ↔ P 87377057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 181, value 2. -/
theorem cell2_meet : iter 181 9708562 = iter 181 87377057 := by
  decide +kernel
/-- Cell 3 at j = 2106: u = 11 + 2106*16 = 33707, B = 19415314, arrivals 175/83. -/
theorem cell3_arrivals :
    iter 175 19415314 = 1 ∧ iter 83 174737825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19415314 ↔ P 174737825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 174, value 2. -/
theorem cell3_meet : iter 174 19415314 = iter 174 174737825 := by
  decide +kernel
/-- Cell 4 at j = 2106: u = 19 + 2106*32 = 67411, B = 38828818, arrivals 81/203. -/
theorem cell4_arrivals :
    iter 81 38828818 = 1 ∧ iter 203 349459361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38828818 ↔ P 349459361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 202, value 2. -/
theorem cell4_meet : iter 202 38828818 = iter 202 349459361 := by
  decide +kernel
/-- Cell 5 at j = 2106: u = 3 + 2106*64 = 134787, B = 77637394, arrivals 204/158. -/
theorem cell5_arrivals :
    iter 204 77637394 = 1 ∧ iter 158 698736545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77637394 ↔ P 698736545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 203, value 2. -/
theorem cell5_meet : iter 203 77637394 = iter 203 698736545 := by
  decide +kernel
/-- Cell 6 at j = 2106: u = 99 + 2106*128 = 269667, B = 155328274, arrivals 159/113. -/
theorem cell6_arrivals :
    iter 159 155328274 = 1 ∧ iter 113 1397954465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155328274 ↔ P 1397954465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 155328274 = iter 158 1397954465 := by
  decide +kernel
/-- Cell 7 at j = 2106: u = 35 + 2106*256 = 539171, B = 310562578, arrivals 122/160. -/
theorem cell7_arrivals :
    iter 122 310562578 = 1 ∧ iter 160 2795063201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310562578 ↔ P 2795063201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 159, value 2. -/
theorem cell7_meet : iter 159 310562578 = iter 159 2795063201 := by
  decide +kernel
/-- Cell 8 at j = 2106: u = 419 + 2106*512 = 1078691, B = 621326098, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 621326098 = 1 ∧ iter 142 5591934881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621326098 ↔ P 5591934881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 14011427. -/
theorem cell8_meet : iter 34 621326098 = iter 34 5591934881 := by
  decide +kernel
/-- Cell 9 at j = 2106: u = 675 + 2106*1024 = 2157219, B = 1242558226, arrivals 162/162. -/
theorem cell9_arrivals :
    iter 162 1242558226 = 1 ∧ iter 162 11183024033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1242558226 ↔ P 11183024033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 77, value 11108. -/
theorem cell9_meet : iter 77 1242558226 = iter 77 11183024033 := by
  decide +kernel
/-- Cell 10 at j = 2106: u = 163 + 2106*2048 = 4313251, B = 2484432658, arrivals 163/171. -/
theorem cell10_arrivals :
    iter 163 2484432658 = 1 ∧ iter 171 22359893921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2484432658 ↔ P 22359893921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2484432658 = iter 170 22359893921 := by
  decide +kernel
/-- Cell 11 at j = 2106: u = 1187 + 2106*4096 = 8627363, B = 4969361170, arrivals 91/91. -/
theorem cell11_arrivals :
    iter 91 4969361170 = 1 ∧ iter 91 44724250529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4969361170 ↔ P 44724250529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 88543820. -/
theorem cell11_meet : iter 28 4969361170 = iter 28 44724250529 := by
  decide +kernel
/-- Cell 12 at j = 2106: u = 7331 + 2106*8192 = 17259683, B = 9941577490, arrivals 225/165. -/
theorem cell12_arrivals :
    iter 225 9941577490 = 1 ∧ iter 165 89474197409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9941577490 ↔ P 89474197409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 224, value 2. -/
theorem cell12_meet : iter 224 9941577490 = iter 224 89474197409 := by
  decide +kernel
/-- Cell 13 at j = 2106: u = 3235 + 2106*16384 = 34507939, B = 19876572946, arrivals 158/174. -/
theorem cell13_arrivals :
    iter 158 19876572946 = 1 ∧ iter 174 178889156513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19876572946 ↔ P 178889156513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 19876572946 = iter 173 178889156513 := by
  decide +kernel
/-- Cell 14 at j = 2106: u = 11427 + 2106*32768 = 69020835, B = 39756001042, arrivals 167/213. -/
theorem cell14_arrivals :
    iter 167 39756001042 = 1 ∧ iter 213 357804009377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39756001042 ↔ P 357804009377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 212, value 2. -/
theorem cell14_meet : iter 212 39756001042 = iter 212 357804009377 := by
  decide +kernel
/-- Cell 16 at j = 2106: u = 27811 + 2106*131072 = 276065443, B = 159013695250, arrivals 226/226. -/
theorem cell16_arrivals :
    iter 226 159013695250 = 1 ∧ iter 226 1431123257249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159013695250 ↔ P 1431123257249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 51, value 6648041. -/
theorem cell16_meet : iter 51 159013695250 = iter 51 1431123257249 := by
  decide +kernel
/-- Cell 17 at j = 2106: u = 224419 + 2106*262144 = 552299683, B = 318124617490, arrivals 124/189. -/
theorem cell17_arrivals :
    iter 124 318124617490 = 1 ∧ iter 189 2863121557409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318124617490 ↔ P 2863121557409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 318124617490 ≠ iter k 2863121557409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2106: u = 93347 + 2106*524288 = 1104243875, B = 636044472082, arrivals 282/217. -/
theorem cell18_arrivals :
    iter 282 636044472082 = 1 ∧ iter 217 5724400248737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636044472082 ↔ P 5724400248737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 636044472082 ≠ iter k 5724400248737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2106: u = 409824419 + 2106*452984832 = 954395880611, B = 549732027232018, arrivals 236/252. -/
theorem cell28_arrivals :
    iter 236 549732027232018 = 1 ∧ iter 252 4947588245088161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549732027232018 ↔ P 4947588245088161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 251, value 2. -/
theorem cell28_meet : iter 251 549732027232018 = iter 251 4947588245088161 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2106: [17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 318124617490 ≠ iter k 2863121557409 ∧
    iter k 636044472082 ≠ iter k 5724400248737 :=
  ⟨cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2106

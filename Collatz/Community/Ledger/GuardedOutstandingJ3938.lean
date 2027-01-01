set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3938.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3938, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3938 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3938.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3938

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










/-- Cell 0 at j = 3938: u = 0 + 3938*2 = 7876, B = 4536658, arrivals 165/81. -/
theorem cell0_arrivals :
    iter 165 4536658 = 1 ∧ iter 81 40829921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4536658 ↔ P 40829921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4536658 = iter 164 40829921 := by
  decide +kernel
/-- Cell 1 at j = 3938: u = 1 + 3938*4 = 15753, B = 9073810, arrivals 63/166. -/
theorem cell1_arrivals :
    iter 63 9073810 = 1 ∧ iter 166 81664289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9073810 ↔ P 81664289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9073810 ≠ iter k 81664289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3938: u = 7 + 3938*8 = 31511, B = 18150418, arrivals 167/129. -/
theorem cell2_arrivals :
    iter 167 18150418 = 1 ∧ iter 129 163353761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18150418 ↔ P 163353761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 18150418 = iter 166 163353761 := by
  decide +kernel
/-- Cell 3 at j = 3938: u = 11 + 3938*16 = 63019, B = 36299026, arrivals 228/149. -/
theorem cell3_arrivals :
    iter 228 36299026 = 1 ∧ iter 149 326691233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36299026 ↔ P 326691233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36299026 ≠ iter k 326691233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3938: u = 19 + 3938*32 = 126035, B = 72596242, arrivals 207/207. -/
theorem cell4_arrivals :
    iter 207 72596242 = 1 ∧ iter 207 653366177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72596242 ↔ P 653366177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 920873. -/
theorem cell4_meet : iter 38 72596242 = iter 38 653366177 := by
  decide +kernel
/-- Cell 5 at j = 3938: u = 3 + 3938*64 = 252035, B = 145172242, arrivals 208/124. -/
theorem cell5_arrivals :
    iter 208 145172242 = 1 ∧ iter 124 1306550177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145172242 ↔ P 1306550177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 207, value 2. -/
theorem cell5_meet : iter 207 145172242 = iter 207 1306550177 := by
  decide +kernel
/-- Cell 6 at j = 3938: u = 99 + 3938*128 = 504163, B = 290397970, arrivals 133/163. -/
theorem cell6_arrivals :
    iter 133 290397970 = 1 ∧ iter 163 2613581729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290397970 ↔ P 2613581729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 290397970 = iter 162 2613581729 := by
  decide +kernel
/-- Cell 7 at j = 3938: u = 35 + 3938*256 = 1008163, B = 580701970, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 580701970 = 1 ∧ iter 172 5226317729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580701970 ↔ P 5226317729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 81, value 974. -/
theorem cell7_meet : iter 81 580701970 = iter 81 5226317729 := by
  decide +kernel
/-- Cell 8 at j = 3938: u = 419 + 3938*512 = 2016675, B = 1161604882, arrivals 219/173. -/
theorem cell8_arrivals :
    iter 219 1161604882 = 1 ∧ iter 173 10454443937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1161604882 ↔ P 10454443937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 218, value 2. -/
theorem cell8_meet : iter 218 1161604882 = iter 218 10454443937 := by
  decide +kernel
/-- Cell 9 at j = 3938: u = 675 + 3938*1024 = 4033187, B = 2323115794, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2323115794 = 1 ∧ iter 136 20908042145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2323115794 ↔ P 20908042145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 53, value 5900330. -/
theorem cell9_meet : iter 53 2323115794 = iter 53 20908042145 := by
  decide +kernel
/-- Cell 10 at j = 3938: u = 163 + 3938*2048 = 8065187, B = 4645547794, arrivals 137/175. -/
theorem cell10_arrivals :
    iter 137 4645547794 = 1 ∧ iter 175 41809930145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4645547794 ↔ P 41809930145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4645547794 = iter 174 41809930145 := by
  decide +kernel
/-- Cell 11 at j = 3938: u = 1187 + 3938*4096 = 16131235, B = 9291591442, arrivals 152/92. -/
theorem cell11_arrivals :
    iter 152 9291591442 = 1 ∧ iter 92 83624322977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9291591442 ↔ P 83624322977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 9291591442 = iter 151 83624322977 := by
  decide +kernel
/-- Cell 12 at j = 3938: u = 7331 + 3938*8192 = 32267427, B = 18586038034, arrivals 139/131. -/
theorem cell12_arrivals :
    iter 139 18586038034 = 1 ∧ iter 131 167274342305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18586038034 ↔ P 167274342305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 18586038034 = iter 138 167274342305 := by
  decide +kernel
/-- Cell 13 at j = 3938: u = 3235 + 3938*16384 = 64523427, B = 37165494034, arrivals 216/216. -/
theorem cell13_arrivals :
    iter 216 37165494034 = 1 ∧ iter 216 334489446305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37165494034 ↔ P 334489446305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 44197373. -/
theorem cell13_meet : iter 43 37165494034 = iter 43 334489446305 := by
  decide +kernel
/-- Cell 14 at j = 3938: u = 11427 + 3938*32768 = 129051811, B = 74333843218, arrivals 236/141. -/
theorem cell14_arrivals :
    iter 236 74333843218 = 1 ∧ iter 141 669004588961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74333843218 ↔ P 669004588961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74333843218 ≠ iter k 669004588961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3938: u = 27811 + 3938*131072 = 516189347, B = 297325063954, arrivals 154/311. -/
theorem cell16_arrivals :
    iter 154 297325063954 = 1 ∧ iter 311 2675925575585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297325063954 ↔ P 2675925575585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 297325063954 ≠ iter k 2675925575585 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3938: u = 224419 + 3938*262144 = 1032547491, B = 594747354898, arrivals 182/228. -/
theorem cell17_arrivals :
    iter 182 594747354898 = 1 ∧ iter 228 5352726194081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594747354898 ↔ P 5352726194081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 594747354898 = iter 227 5352726194081 := by
  decide +kernel
/-- Cell 18 at j = 3938: u = 93347 + 3938*524288 = 2064739491, B = 1189289946898, arrivals 137/221. -/
theorem cell18_arrivals :
    iter 137 1189289946898 = 1 ∧ iter 221 10703609522081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1189289946898 ↔ P 10703609522081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1189289946898 = iter 220 10703609522081 := by
  decide +kernel
/-- Cell 28 at j = 3938: u = 409824419 + 3938*452984832 = 1784264092835, B = 1027736117473042, arrivals 272/199. -/
theorem cell28_arrivals :
    iter 272 1027736117473042 = 1 ∧ iter 199 9249625057257377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027736117473042 ↔ P 9249625057257377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1027736117473042 ≠ iter k 9249625057257377 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3938: [1, 3, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9073810 ≠ iter k 81664289 ∧
    iter k 36299026 ≠ iter k 326691233 ∧
    iter k 74333843218 ≠ iter k 669004588961 ∧
    iter k 297325063954 ≠ iter k 2675925575585 ∧
    iter k 1027736117473042 ≠ iter k 9249625057257377 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3938

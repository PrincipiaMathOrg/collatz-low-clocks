set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1146.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1146, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1146 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1146.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1146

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










/-- Cell 0 at j = 1146: u = 0 + 1146*2 = 2292, B = 1320274, arrivals 68/130. -/
theorem cell0_arrivals :
    iter 68 1320274 = 1 ∧ iter 130 11882465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1320274 ↔ P 11882465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 1320274 = iter 129 11882465 := by
  decide +kernel
/-- Cell 1 at j = 1146: u = 1 + 1146*4 = 4585, B = 2641042, arrivals 207/207. -/
theorem cell1_arrivals :
    iter 207 2641042 = 1 ∧ iter 207 23769377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2641042 ↔ P 23769377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 148727. -/
theorem cell1_meet : iter 20 2641042 = iter 20 23769377 := by
  decide +kernel
/-- Cell 2 at j = 1146: u = 7 + 1146*8 = 9175, B = 5284882, arrivals 113/189. -/
theorem cell2_arrivals :
    iter 113 5284882 = 1 ∧ iter 189 47563937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5284882 ↔ P 47563937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 5284882 = iter 188 47563937 := by
  decide +kernel
/-- Cell 3 at j = 1146: u = 11 + 1146*16 = 18347, B = 10567954, arrivals 101/68. -/
theorem cell3_arrivals :
    iter 101 10567954 = 1 ∧ iter 68 95111585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10567954 ↔ P 95111585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10567954 ≠ iter k 95111585 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1146: u = 19 + 1146*32 = 36691, B = 21134098, arrivals 134/126. -/
theorem cell4_arrivals :
    iter 134 21134098 = 1 ∧ iter 126 190206881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21134098 ↔ P 190206881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 21134098 = iter 133 190206881 := by
  decide +kernel
/-- Cell 5 at j = 1146: u = 3 + 1146*64 = 73347, B = 42247954, arrivals 73/192. -/
theorem cell5_arrivals :
    iter 73 42247954 = 1 ∧ iter 192 380231585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42247954 ↔ P 380231585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42247954 ≠ iter k 380231585 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1146: u = 99 + 1146*128 = 146787, B = 84549394, arrivals 90/117. -/
theorem cell6_arrivals :
    iter 90 84549394 = 1 ∧ iter 117 760944545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84549394 ↔ P 760944545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 84549394 ≠ iter k 760944545 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1146: u = 35 + 1146*256 = 293411, B = 169004818, arrivals 156/75. -/
theorem cell7_arrivals :
    iter 156 169004818 = 1 ∧ iter 75 1521043361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169004818 ↔ P 1521043361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 169004818 ≠ iter k 1521043361 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1146: u = 419 + 1146*512 = 587171, B = 338210578, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 338210578 = 1 ∧ iter 138 3043895201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338210578 ↔ P 3043895201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 128559332. -/
theorem cell8_meet : iter 22 338210578 = iter 22 3043895201 := by
  decide +kernel
/-- Cell 9 at j = 1146: u = 675 + 1146*1024 = 1174179, B = 676327186, arrivals 177/139. -/
theorem cell9_arrivals :
    iter 177 676327186 = 1 ∧ iter 139 6086944673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676327186 ↔ P 6086944673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 676327186 = iter 176 6086944673 := by
  decide +kernel
/-- Cell 10 at j = 1146: u = 163 + 1146*2048 = 2347171, B = 1351970578, arrivals 140/94. -/
theorem cell10_arrivals :
    iter 140 1351970578 = 1 ∧ iter 94 12167735201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1351970578 ↔ P 12167735201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 1351970578 = iter 139 12167735201 := by
  decide +kernel
/-- Cell 11 at j = 1146: u = 1187 + 1146*4096 = 4695203, B = 2704437010, arrivals 95/133. -/
theorem cell11_arrivals :
    iter 95 2704437010 = 1 ∧ iter 133 24339933089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2704437010 ↔ P 24339933089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 2. -/
theorem cell11_meet : iter 132 2704437010 = iter 132 24339933089 := by
  decide +kernel
/-- Cell 12 at j = 1146: u = 7331 + 1146*8192 = 9395363, B = 5411729170, arrivals 199/161. -/
theorem cell12_arrivals :
    iter 199 5411729170 = 1 ∧ iter 161 48705562529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5411729170 ↔ P 48705562529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 5411729170 = iter 198 48705562529 := by
  decide +kernel
/-- Cell 13 at j = 1146: u = 3235 + 1146*16384 = 18779299, B = 10816876306, arrivals 162/208. -/
theorem cell13_arrivals :
    iter 162 10816876306 = 1 ∧ iter 208 97351886753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10816876306 ↔ P 97351886753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 10816876306 = iter 207 97351886753 := by
  decide +kernel
/-- Cell 14 at j = 1146: u = 11427 + 1146*32768 = 37563555, B = 21636607762, arrivals 220/182. -/
theorem cell14_arrivals :
    iter 220 21636607762 = 1 ∧ iter 182 194729469857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21636607762 ↔ P 194729469857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 219, value 2. -/
theorem cell14_meet : iter 219 21636607762 = iter 219 194729469857 := by
  decide +kernel
/-- Cell 16 at j = 1146: u = 27811 + 1146*131072 = 150236323, B = 86536122130, arrivals 81/146. -/
theorem cell16_arrivals :
    iter 81 86536122130 = 1 ∧ iter 146 778825099169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86536122130 ↔ P 778825099169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 86536122130 ≠ iter k 778825099169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1146: u = 224419 + 1146*262144 = 300641443, B = 173169471250, arrivals 166/185. -/
theorem cell17_arrivals :
    iter 166 173169471250 = 1 ∧ iter 185 1558525241249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173169471250 ↔ P 1558525241249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 173169471250 ≠ iter k 1558525241249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1146: u = 93347 + 1146*524288 = 600927395, B = 346134179602, arrivals 121/205. -/
theorem cell18_arrivals :
    iter 121 346134179602 = 1 ∧ iter 205 3115207616417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346134179602 ↔ P 3115207616417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 346134179602 = iter 204 3115207616417 := by
  decide +kernel
/-- Cell 28 at j = 1146: u = 409824419 + 1146*452984832 = 519530441891, B = 299249534529298, arrivals 210/145. -/
theorem cell28_arrivals :
    iter 210 299249534529298 = 1 ∧ iter 145 2693245810763681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299249534529298 ↔ P 2693245810763681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 299249534529298 ≠ iter k 2693245810763681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1146: [3, 5, 6, 7, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10567954 ≠ iter k 95111585 ∧
    iter k 42247954 ≠ iter k 380231585 ∧
    iter k 84549394 ≠ iter k 760944545 ∧
    iter k 169004818 ≠ iter k 1521043361 ∧
    iter k 86536122130 ≠ iter k 778825099169 ∧
    iter k 173169471250 ≠ iter k 1558525241249 ∧
    iter k 299249534529298 ≠ iter k 2693245810763681 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1146

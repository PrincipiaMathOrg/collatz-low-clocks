set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3005.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3005, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3005 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3005.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3005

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










/-- Cell 0 at j = 3005: u = 0 + 3005*2 = 6010, B = 3461842, arrivals 52/106. -/
theorem cell0_arrivals :
    iter 52 3461842 = 1 ∧ iter 106 31156577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3461842 ↔ P 31156577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 3461842 = iter 105 31156577 := by
  decide +kernel
/-- Cell 1 at j = 3005: u = 1 + 3005*4 = 12021, B = 6924178, arrivals 137/145. -/
theorem cell1_arrivals :
    iter 137 6924178 = 1 ∧ iter 145 62317601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6924178 ↔ P 62317601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 6924178 = iter 144 62317601 := by
  decide +kernel
/-- Cell 2 at j = 3005: u = 7 + 3005*8 = 24047, B = 13851154, arrivals 89/108. -/
theorem cell2_arrivals :
    iter 89 13851154 = 1 ∧ iter 108 124660385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13851154 ↔ P 124660385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13851154 ≠ iter k 124660385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3005: u = 11 + 3005*16 = 48091, B = 27700498, arrivals 74/239. -/
theorem cell3_arrivals :
    iter 74 27700498 = 1 ∧ iter 239 249304481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27700498 ↔ P 249304481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27700498 ≠ iter k 249304481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3005: u = 19 + 3005*32 = 96179, B = 55399186, arrivals 121/278. -/
theorem cell4_arrivals :
    iter 121 55399186 = 1 ∧ iter 278 498592673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55399186 ↔ P 498592673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55399186 ≠ iter k 498592673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3005: u = 3 + 3005*64 = 192323, B = 110778130, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 110778130 = 1 ∧ iter 141 997003169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110778130 ↔ P 997003169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 73, value 5285. -/
theorem cell5_meet : iter 73 110778130 = iter 73 997003169 := by
  decide +kernel
/-- Cell 6 at j = 3005: u = 99 + 3005*128 = 384739, B = 221609746, arrivals 77/112. -/
theorem cell6_arrivals :
    iter 77 221609746 = 1 ∧ iter 112 1994487713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221609746 ↔ P 1994487713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 221609746 ≠ iter k 1994487713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3005: u = 35 + 3005*256 = 769315, B = 443125522, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 443125522 = 1 ∧ iter 151 3988129697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443125522 ↔ P 3988129697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 9357734. -/
theorem cell7_meet : iter 23 443125522 = iter 23 3988129697 := by
  decide +kernel
/-- Cell 8 at j = 3005: u = 419 + 3005*512 = 1538979, B = 886451986, arrivals 114/160. -/
theorem cell8_arrivals :
    iter 114 886451986 = 1 ∧ iter 160 7978067873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886451986 ↔ P 7978067873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 886451986 = iter 159 7978067873 := by
  decide +kernel
/-- Cell 9 at j = 3005: u = 675 + 3005*1024 = 3077795, B = 1772810002, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 1772810002 = 1 ∧ iter 161 15955290017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1772810002 ↔ P 15955290017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 14039039. -/
theorem cell9_meet : iter 26 1772810002 = iter 26 15955290017 := by
  decide +kernel
/-- Cell 10 at j = 3005: u = 163 + 3005*2048 = 6154403, B = 3544936210, arrivals 257/116. -/
theorem cell10_arrivals :
    iter 257 3544936210 = 1 ∧ iter 116 31904425889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3544936210 ↔ P 31904425889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3544936210 ≠ iter k 31904425889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3005: u = 1187 + 3005*4096 = 12309667, B = 7090368274, arrivals 220/147. -/
theorem cell11_arrivals :
    iter 220 7090368274 = 1 ∧ iter 147 63813314465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7090368274 ↔ P 63813314465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7090368274 ≠ iter k 63813314465 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3005: u = 7331 + 3005*8192 = 24624291, B = 14183591698, arrivals 129/118. -/
theorem cell12_arrivals :
    iter 129 14183591698 = 1 ∧ iter 118 127652325281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14183591698 ↔ P 127652325281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14183591698 ≠ iter k 127652325281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3005: u = 3235 + 3005*16384 = 49237155, B = 28360601362, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 28360601362 = 1 ∧ iter 157 255245412257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28360601362 ↔ P 255245412257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 20. -/
theorem cell13_meet : iter 151 28360601362 = iter 151 255245412257 := by
  decide +kernel
/-- Cell 14 at j = 3005: u = 11427 + 3005*32768 = 98479267, B = 56724057874, arrivals 188/150. -/
theorem cell14_arrivals :
    iter 188 56724057874 = 1 ∧ iter 150 510516520865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56724057874 ↔ P 510516520865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 56724057874 = iter 187 510516520865 := by
  decide +kernel
/-- Cell 16 at j = 3005: u = 27811 + 3005*131072 = 393899171, B = 226885922578, arrivals 122/198. -/
theorem cell16_arrivals :
    iter 122 226885922578 = 1 ∧ iter 198 2041973303201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226885922578 ↔ P 2041973303201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 226885922578 = iter 197 2041973303201 := by
  decide +kernel
/-- Cell 17 at j = 3005: u = 224419 + 3005*262144 = 787967139, B = 453869072146, arrivals 153/207. -/
theorem cell17_arrivals :
    iter 153 453869072146 = 1 ∧ iter 207 4084821649313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453869072146 ↔ P 4084821649313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 453869072146 = iter 206 4084821649313 := by
  decide +kernel
/-- Cell 18 at j = 3005: u = 93347 + 3005*524288 = 1575578787, B = 907533381394, arrivals 138/154. -/
theorem cell18_arrivals :
    iter 138 907533381394 = 1 ∧ iter 154 8167800432545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 907533381394 ↔ P 8167800432545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 153, value 2. -/
theorem cell18_meet : iter 153 907533381394 = iter 153 8167800432545 := by
  decide +kernel
/-- Cell 28 at j = 3005: u = 409824419 + 3005*452984832 = 1361629244579, B = 784298444877586, arrivals 232/213. -/
theorem cell28_arrivals :
    iter 232 784298444877586 = 1 ∧ iter 213 7058686003898273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784298444877586 ↔ P 7058686003898273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 784298444877586 ≠ iter k 7058686003898273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3005: [2, 3, 4, 6, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13851154 ≠ iter k 124660385 ∧
    iter k 27700498 ≠ iter k 249304481 ∧
    iter k 55399186 ≠ iter k 498592673 ∧
    iter k 221609746 ≠ iter k 1994487713 ∧
    iter k 3544936210 ≠ iter k 31904425889 ∧
    iter k 7090368274 ≠ iter k 63813314465 ∧
    iter k 14183591698 ≠ iter k 127652325281 ∧
    iter k 784298444877586 ≠ iter k 7058686003898273 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3005

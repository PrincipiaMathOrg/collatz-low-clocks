set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 435.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 435, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 435 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 435.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ435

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










/-- Cell 0 at j = 435: u = 0 + 435*2 = 870, B = 501202, arrivals 62/92. -/
theorem cell0_arrivals :
    iter 62 501202 = 1 ∧ iter 92 4510817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501202 ↔ P 4510817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 91, value 2. -/
theorem cell0_meet : iter 91 501202 = iter 91 4510817 := by
  decide +kernel
/-- Cell 1 at j = 435: u = 1 + 435*4 = 1741, B = 1002898, arrivals 101/109. -/
theorem cell1_arrivals :
    iter 101 1002898 = 1 ∧ iter 109 9026081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002898 ↔ P 9026081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 1002898 = iter 108 9026081 := by
  decide +kernel
/-- Cell 2 at j = 435: u = 7 + 435*8 = 3487, B = 2008594, arrivals 78/167. -/
theorem cell2_arrivals :
    iter 78 2008594 = 1 ∧ iter 167 18077345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2008594 ↔ P 18077345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2008594 ≠ iter k 18077345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 435: u = 11 + 435*16 = 6971, B = 4015378, arrivals 130/187. -/
theorem cell3_arrivals :
    iter 130 4015378 = 1 ∧ iter 187 36138401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4015378 ↔ P 36138401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4015378 ≠ iter k 36138401 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 435: u = 19 + 435*32 = 13939, B = 8028946, arrivals 161/169. -/
theorem cell4_arrivals :
    iter 161 8028946 = 1 ∧ iter 169 72260513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8028946 ↔ P 72260513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 8028946 = iter 168 72260513 := by
  decide +kernel
/-- Cell 5 at j = 435: u = 3 + 435*64 = 27843, B = 16037650, arrivals 81/113. -/
theorem cell5_arrivals :
    iter 81 16037650 = 1 ∧ iter 113 144338849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16037650 ↔ P 144338849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 112, value 2. -/
theorem cell5_meet : iter 112 16037650 = iter 112 144338849 := by
  decide +kernel
/-- Cell 6 at j = 435: u = 99 + 435*128 = 55779, B = 32128786, arrivals 114/190. -/
theorem cell6_arrivals :
    iter 114 32128786 = 1 ∧ iter 190 289159073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32128786 ↔ P 289159073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 32128786 = iter 189 289159073 := by
  decide +kernel
/-- Cell 7 at j = 435: u = 35 + 435*256 = 111395, B = 64163602, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 64163602 = 1 ∧ iter 118 577472417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64163602 ↔ P 577472417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 21679670. -/
theorem cell7_meet : iter 19 64163602 = iter 19 577472417 := by
  decide +kernel
/-- Cell 8 at j = 435: u = 419 + 435*512 = 223139, B = 128528146, arrivals 54/154. -/
theorem cell8_arrivals :
    iter 54 128528146 = 1 ∧ iter 154 1156753313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128528146 ↔ P 1156753313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 153, value 2. -/
theorem cell8_meet : iter 153 128528146 = iter 153 1156753313 := by
  decide +kernel
/-- Cell 9 at j = 435: u = 675 + 435*1024 = 446115, B = 256962322, arrivals 136/174. -/
theorem cell9_arrivals :
    iter 136 256962322 = 1 ∧ iter 174 2312660897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256962322 ↔ P 2312660897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 256962322 = iter 173 2312660897 := by
  decide +kernel
/-- Cell 10 at j = 435: u = 163 + 435*2048 = 891043, B = 513240850, arrivals 129/213. -/
theorem cell10_arrivals :
    iter 129 513240850 = 1 ∧ iter 213 4619167649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513240850 ↔ P 4619167649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 513240850 = iter 212 4619167649 := by
  decide +kernel
/-- Cell 11 at j = 435: u = 1187 + 435*4096 = 1782947, B = 1026977554, arrivals 119/141. -/
theorem cell11_arrivals :
    iter 119 1026977554 = 1 ∧ iter 141 9242797985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026977554 ↔ P 9242797985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 1026977554 = iter 140 9242797985 := by
  decide +kernel
/-- Cell 12 at j = 435: u = 7331 + 435*8192 = 3570851, B = 2056810258, arrivals 120/177. -/
theorem cell12_arrivals :
    iter 120 2056810258 = 1 ∧ iter 177 18511292321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2056810258 ↔ P 18511292321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2056810258 ≠ iter k 18511292321 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 435: u = 3235 + 435*16384 = 7130275, B = 4107038482, arrivals 159/205. -/
theorem cell13_arrivals :
    iter 159 4107038482 = 1 ∧ iter 205 36963346337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4107038482 ↔ P 36963346337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 4107038482 = iter 204 36963346337 := by
  decide +kernel
/-- Cell 14 at j = 435: u = 11427 + 435*32768 = 14265507, B = 8216932114, arrivals 122/114. -/
theorem cell14_arrivals :
    iter 122 8216932114 = 1 ∧ iter 114 73952389025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8216932114 ↔ P 73952389025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 121, value 2. -/
theorem cell14_meet : iter 121 8216932114 = iter 121 73952389025 := by
  decide +kernel
/-- Cell 16 at j = 435: u = 27811 + 435*131072 = 57044131, B = 32857419538, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 32857419538 = 1 ∧ iter 208 295716775841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32857419538 ↔ P 295716775841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 493974956. -/
theorem cell16_meet : iter 33 32857419538 = iter 33 295716775841 := by
  decide +kernel
/-- Cell 17 at j = 435: u = 224419 + 435*262144 = 114257059, B = 65812066066, arrivals 144/266. -/
theorem cell17_arrivals :
    iter 144 65812066066 = 1 ∧ iter 266 592308594593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65812066066 ↔ P 592308594593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 65812066066 = iter 265 592308594593 := by
  decide +kernel
/-- Cell 18 at j = 435: u = 93347 + 435*524288 = 228158627, B = 131419369234, arrivals 183/221. -/
theorem cell18_arrivals :
    iter 183 131419369234 = 1 ∧ iter 221 1182774323105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131419369234 ↔ P 1182774323105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 131419369234 = iter 220 1182774323105 := by
  decide +kernel
/-- Cell 28 at j = 435: u = 409824419 + 435*452984832 = 197458226339, B = 113735938371346, arrivals 280/169. -/
theorem cell28_arrivals :
    iter 280 113735938371346 = 1 ∧ iter 169 1023623445342113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113735938371346 ↔ P 1023623445342113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 113735938371346 ≠ iter k 1023623445342113 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 435: [2, 3, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2008594 ≠ iter k 18077345 ∧
    iter k 4015378 ≠ iter k 36138401 ∧
    iter k 2056810258 ≠ iter k 18511292321 ∧
    iter k 113735938371346 ≠ iter k 1023623445342113 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ435

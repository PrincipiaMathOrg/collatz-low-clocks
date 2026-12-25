set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1173.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1173, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1173 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1173.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1173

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










/-- Cell 0 at j = 1173: u = 0 + 1173*2 = 2346, B = 1351378, arrivals 149/149. -/
theorem cell0_arrivals :
    iter 149 1351378 = 1 ∧ iter 149 12162401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1351378 ↔ P 12162401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 61, value 3260. -/
theorem cell0_meet : iter 61 1351378 = iter 61 12162401 := by
  decide +kernel
/-- Cell 1 at j = 1173: u = 1 + 1173*4 = 4693, B = 2703250, arrivals 150/150. -/
theorem cell1_arrivals :
    iter 150 2703250 = 1 ∧ iter 150 24329249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2703250 ↔ P 24329249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 84, value 47. -/
theorem cell1_meet : iter 84 2703250 = iter 84 24329249 := by
  decide +kernel
/-- Cell 2 at j = 1173: u = 7 + 1173*8 = 9391, B = 5409298, arrivals 178/94. -/
theorem cell2_arrivals :
    iter 178 5409298 = 1 ∧ iter 94 48683681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5409298 ↔ P 48683681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 177, value 2. -/
theorem cell2_meet : iter 177 5409298 = iter 177 48683681 := by
  decide +kernel
/-- Cell 3 at j = 1173: u = 11 + 1173*16 = 18779, B = 10816786, arrivals 190/87. -/
theorem cell3_arrivals :
    iter 190 10816786 = 1 ∧ iter 87 97351073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10816786 ↔ P 97351073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10816786 ≠ iter k 97351073 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1173: u = 19 + 1173*32 = 37555, B = 21631762, arrivals 64/248. -/
theorem cell4_arrivals :
    iter 64 21631762 = 1 ∧ iter 248 194685857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21631762 ↔ P 194685857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 247, value 2. -/
theorem cell4_meet : iter 247 21631762 = iter 247 194685857 := by
  decide +kernel
/-- Cell 5 at j = 1173: u = 3 + 1173*64 = 75075, B = 43243282, arrivals 154/100. -/
theorem cell5_arrivals :
    iter 154 43243282 = 1 ∧ iter 100 389189537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43243282 ↔ P 389189537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 43243282 = iter 153 389189537 := by
  decide +kernel
/-- Cell 6 at j = 1173: u = 99 + 1173*128 = 150243, B = 86540050, arrivals 193/155. -/
theorem cell6_arrivals :
    iter 193 86540050 = 1 ∧ iter 155 778860449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86540050 ↔ P 778860449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 192, value 2. -/
theorem cell6_meet : iter 192 86540050 = iter 192 778860449 := by
  decide +kernel
/-- Cell 7 at j = 1173: u = 35 + 1173*256 = 300323, B = 172986130, arrivals 183/156. -/
theorem cell7_arrivals :
    iter 183 172986130 = 1 ∧ iter 156 1556875169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172986130 ↔ P 1556875169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 172986130 ≠ iter k 1556875169 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1173: u = 419 + 1173*512 = 600995, B = 346173202, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 346173202 = 1 ∧ iter 122 3115558817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346173202 ↔ P 3115558817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 14620673. -/
theorem cell8_meet : iter 22 346173202 = iter 22 3115558817 := by
  decide +kernel
/-- Cell 9 at j = 1173: u = 675 + 1173*1024 = 1201827, B = 692252434, arrivals 169/196. -/
theorem cell9_arrivals :
    iter 169 692252434 = 1 ∧ iter 196 6230271905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692252434 ↔ P 6230271905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 692252434 ≠ iter k 6230271905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1173: u = 163 + 1173*2048 = 2402467, B = 1383821074, arrivals 178/178. -/
theorem cell10_arrivals :
    iter 178 1383821074 = 1 ∧ iter 178 12454389665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1383821074 ↔ P 12454389665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 112, value 47. -/
theorem cell10_meet : iter 112 1383821074 = iter 112 12454389665 := by
  decide +kernel
/-- Cell 11 at j = 1173: u = 1187 + 1173*4096 = 4805795, B = 2768138002, arrivals 103/103. -/
theorem cell11_arrivals :
    iter 103 2768138002 = 1 ∧ iter 103 24913242017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2768138002 ↔ P 24913242017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 2926118. -/
theorem cell11_meet : iter 40 2768138002 = iter 40 24913242017 := by
  decide +kernel
/-- Cell 12 at j = 1173: u = 7331 + 1173*8192 = 9616547, B = 5539131154, arrivals 188/156. -/
theorem cell12_arrivals :
    iter 188 5539131154 = 1 ∧ iter 156 49852180385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5539131154 ↔ P 49852180385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 5539131154 = iter 187 49852180385 := by
  decide +kernel
/-- Cell 13 at j = 1173: u = 3235 + 1173*16384 = 19221667, B = 11071680274, arrivals 157/73. -/
theorem cell13_arrivals :
    iter 157 11071680274 = 1 ∧ iter 73 99645122465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11071680274 ↔ P 99645122465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 2. -/
theorem cell13_meet : iter 156 11071680274 = iter 156 99645122465 := by
  decide +kernel
/-- Cell 14 at j = 1173: u = 11427 + 1173*32768 = 38448291, B = 22146215698, arrivals 174/174. -/
theorem cell14_arrivals :
    iter 174 22146215698 = 1 ∧ iter 174 199315941281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22146215698 ↔ P 199315941281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 145, value 911. -/
theorem cell14_meet : iter 145 22146215698 = iter 145 199315941281 := by
  decide +kernel
/-- Cell 16 at j = 1173: u = 27811 + 1173*131072 = 153775267, B = 88574553874, arrivals 108/146. -/
theorem cell16_arrivals :
    iter 108 88574553874 = 1 ∧ iter 146 797170984865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88574553874 ↔ P 797170984865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 88574553874 = iter 145 797170984865 := by
  decide +kernel
/-- Cell 17 at j = 1173: u = 224419 + 1173*262144 = 307719331, B = 177246334738, arrivals 166/204. -/
theorem cell17_arrivals :
    iter 166 177246334738 = 1 ∧ iter 204 1595217012641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177246334738 ↔ P 1595217012641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 177246334738 = iter 203 1595217012641 := by
  decide +kernel
/-- Cell 18 at j = 1173: u = 93347 + 1173*524288 = 615083171, B = 354287906578, arrivals 167/251. -/
theorem cell18_arrivals :
    iter 167 354287906578 = 1 ∧ iter 251 3188591159201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354287906578 ↔ P 3188591159201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 354287906578 = iter 250 3188591159201 := by
  decide +kernel
/-- Cell 28 at j = 1173: u = 409824419 + 1173*452984832 = 531761032355, B = 306294354636562, arrivals 167/199. -/
theorem cell28_arrivals :
    iter 167 306294354636562 = 1 ∧ iter 199 2756649191729057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306294354636562 ↔ P 2756649191729057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 198, value 2. -/
theorem cell28_meet : iter 198 306294354636562 = iter 198 2756649191729057 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1173: [3, 7, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10816786 ≠ iter k 97351073 ∧
    iter k 172986130 ≠ iter k 1556875169 ∧
    iter k 692252434 ≠ iter k 6230271905 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ1173

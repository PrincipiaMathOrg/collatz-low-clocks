set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2461.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2461, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2461 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2461.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2461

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










/-- Cell 0 at j = 2461: u = 0 + 2461*2 = 4922, B = 2835154, arrivals 131/177. -/
theorem cell0_arrivals :
    iter 131 2835154 = 1 ∧ iter 177 25516385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2835154 ↔ P 25516385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 176, value 2. -/
theorem cell0_meet : iter 176 2835154 = iter 176 25516385 := by
  decide +kernel
/-- Cell 1 at j = 2461: u = 1 + 2461*4 = 9845, B = 5670802, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 5670802 = 1 ∧ iter 75 51037217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5670802 ↔ P 51037217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 57, value 101. -/
theorem cell1_meet : iter 57 5670802 = iter 57 51037217 := by
  decide +kernel
/-- Cell 2 at j = 2461: u = 7 + 2461*8 = 19695, B = 11344402, arrivals 179/76. -/
theorem cell2_arrivals :
    iter 179 11344402 = 1 ∧ iter 76 102099617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11344402 ↔ P 102099617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11344402 ≠ iter k 102099617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2461: u = 11 + 2461*16 = 39387, B = 22686994, arrivals 96/142. -/
theorem cell3_arrivals :
    iter 96 22686994 = 1 ∧ iter 142 204182945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22686994 ↔ P 204182945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 22686994 = iter 141 204182945 := by
  decide +kernel
/-- Cell 4 at j = 2461: u = 19 + 2461*32 = 78771, B = 45372178, arrivals 143/162. -/
theorem cell4_arrivals :
    iter 143 45372178 = 1 ∧ iter 162 408349601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45372178 ↔ P 408349601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45372178 ≠ iter k 408349601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2461: u = 3 + 2461*64 = 157507, B = 90724114, arrivals 182/98. -/
theorem cell5_arrivals :
    iter 182 90724114 = 1 ∧ iter 98 816517025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90724114 ↔ P 816517025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 90724114 = iter 181 816517025 := by
  decide +kernel
/-- Cell 6 at j = 2461: u = 99 + 2461*128 = 315107, B = 181501714, arrivals 110/183. -/
theorem cell6_arrivals :
    iter 110 181501714 = 1 ∧ iter 183 1633515425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181501714 ↔ P 1633515425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 181501714 ≠ iter k 1633515425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2461: u = 35 + 2461*256 = 630051, B = 362909458, arrivals 184/108. -/
theorem cell7_arrivals :
    iter 184 362909458 = 1 ∧ iter 108 3266185121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362909458 ↔ P 3266185121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 183, value 2. -/
theorem cell7_meet : iter 183 362909458 = iter 183 3266185121 := by
  decide +kernel
/-- Cell 8 at j = 2461: u = 419 + 2461*512 = 1260451, B = 726019858, arrivals 185/109. -/
theorem cell8_arrivals :
    iter 185 726019858 = 1 ∧ iter 109 6534178721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726019858 ↔ P 6534178721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 184, value 2. -/
theorem cell8_meet : iter 184 726019858 = iter 184 6534178721 := by
  decide +kernel
/-- Cell 9 at j = 2461: u = 675 + 2461*1024 = 2520739, B = 1451945746, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1451945746 = 1 ∧ iter 140 13067511713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1451945746 ↔ P 13067511713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 91055. -/
theorem cell9_meet : iter 52 1451945746 = iter 52 13067511713 := by
  decide +kernel
/-- Cell 10 at j = 2461: u = 163 + 2461*2048 = 5040291, B = 2903207698, arrivals 187/187. -/
theorem cell10_arrivals :
    iter 187 2903207698 = 1 ∧ iter 187 26128869281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2903207698 ↔ P 26128869281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 93, value 7796. -/
theorem cell10_meet : iter 93 2903207698 = iter 93 26128869281 := by
  decide +kernel
/-- Cell 11 at j = 2461: u = 1187 + 2461*4096 = 10081443, B = 5806911250, arrivals 164/150. -/
theorem cell11_arrivals :
    iter 164 5806911250 = 1 ∧ iter 150 52262201249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5806911250 ↔ P 52262201249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 5806911250 = iter 163 52262201249 := by
  decide +kernel
/-- Cell 12 at j = 2461: u = 7331 + 2461*8192 = 20167843, B = 11616677650, arrivals 189/181. -/
theorem cell12_arrivals :
    iter 189 11616677650 = 1 ∧ iter 181 104550098849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11616677650 ↔ P 104550098849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11616677650 = iter 188 104550098849 := by
  decide +kernel
/-- Cell 13 at j = 2461: u = 3235 + 2461*16384 = 40324259, B = 23226773266, arrivals 114/190. -/
theorem cell13_arrivals :
    iter 114 23226773266 = 1 ∧ iter 190 209040959393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23226773266 ↔ P 209040959393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 189, value 2. -/
theorem cell13_meet : iter 189 23226773266 = iter 189 209040959393 := by
  decide +kernel
/-- Cell 14 at j = 2461: u = 11427 + 2461*32768 = 80653475, B = 46456401682, arrivals 167/229. -/
theorem cell14_arrivals :
    iter 167 46456401682 = 1 ∧ iter 229 418107615137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46456401682 ↔ P 418107615137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 228, value 2. -/
theorem cell14_meet : iter 228 46456401682 = iter 228 418107615137 := by
  decide +kernel
/-- Cell 16 at j = 2461: u = 27811 + 2461*131072 = 322596003, B = 185815297810, arrivals 109/169. -/
theorem cell16_arrivals :
    iter 109 185815297810 = 1 ∧ iter 169 1672337680289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185815297810 ↔ P 1672337680289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 2. -/
theorem cell16_meet : iter 168 185815297810 = iter 168 1672337680289 := by
  decide +kernel
/-- Cell 17 at j = 2461: u = 224419 + 2461*262144 = 645360803, B = 371727822610, arrivals 91/194. -/
theorem cell17_arrivals :
    iter 91 371727822610 = 1 ∧ iter 194 3345550403489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371727822610 ↔ P 3345550403489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 371727822610 ≠ iter k 3345550403489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2461: u = 93347 + 2461*524288 = 1290366115, B = 743250882322, arrivals 119/171. -/
theorem cell18_arrivals :
    iter 119 743250882322 = 1 ∧ iter 171 6689257940897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743250882322 ↔ P 6689257940897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 170, value 2. -/
theorem cell18_meet : iter 170 743250882322 = iter 170 6689257940897 := by
  decide +kernel
/-- Cell 28 at j = 2461: u = 409824419 + 2461*452984832 = 1115205495971, B = 642358365679378, arrivals 200/181. -/
theorem cell28_arrivals :
    iter 200 642358365679378 = 1 ∧ iter 181 5781225291114401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642358365679378 ↔ P 5781225291114401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 642358365679378 ≠ iter k 5781225291114401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2461: [2, 4, 6, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11344402 ≠ iter k 102099617 ∧
    iter k 45372178 ≠ iter k 408349601 ∧
    iter k 181501714 ≠ iter k 1633515425 ∧
    iter k 371727822610 ≠ iter k 3345550403489 ∧
    iter k 642358365679378 ≠ iter k 5781225291114401 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2461

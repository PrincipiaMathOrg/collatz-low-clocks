set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3701.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3701, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3701 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3701.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3701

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










/-- Cell 0 at j = 3701: u = 0 + 3701*2 = 7402, B = 4263634, arrivals 130/157. -/
theorem cell0_arrivals :
    iter 130 4263634 = 1 ∧ iter 157 38372705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4263634 ↔ P 38372705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4263634 ≠ iter k 38372705 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3701: u = 1 + 3701*4 = 14805, B = 8527762, arrivals 158/158. -/
theorem cell1_arrivals :
    iter 158 8527762 = 1 ∧ iter 158 76749857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8527762 ↔ P 76749857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 256412. -/
theorem cell1_meet : iter 32 8527762 = iter 32 76749857 := by
  decide +kernel
/-- Cell 2 at j = 3701: u = 7 + 3701*8 = 29615, B = 17058322, arrivals 132/132. -/
theorem cell2_arrivals :
    iter 132 17058322 = 1 ∧ iter 132 153524897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17058322 ↔ P 153524897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 72128. -/
theorem cell2_meet : iter 38 17058322 = iter 38 153524897 := by
  decide +kernel
/-- Cell 3 at j = 3701: u = 11 + 3701*16 = 59227, B = 34114834, arrivals 155/87. -/
theorem cell3_arrivals :
    iter 155 34114834 = 1 ∧ iter 87 307033505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34114834 ↔ P 307033505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 34114834 = iter 154 307033505 := by
  decide +kernel
/-- Cell 4 at j = 3701: u = 19 + 3701*32 = 118451, B = 68227858, arrivals 161/172. -/
theorem cell4_arrivals :
    iter 161 68227858 = 1 ∧ iter 172 614050721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68227858 ↔ P 614050721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68227858 ≠ iter k 614050721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3701: u = 3 + 3701*64 = 236867, B = 136435474, arrivals 97/173. -/
theorem cell5_arrivals :
    iter 97 136435474 = 1 ∧ iter 173 1227919265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136435474 ↔ P 1227919265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 136435474 = iter 172 1227919265 := by
  decide +kernel
/-- Cell 6 at j = 3701: u = 99 + 3701*128 = 473827, B = 272924434, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 272924434 = 1 ∧ iter 174 2456319905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272924434 ↔ P 2456319905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 145, value 911. -/
theorem cell6_meet : iter 145 272924434 = iter 145 2456319905 := by
  decide +kernel
/-- Cell 7 at j = 3701: u = 35 + 3701*256 = 947491, B = 545754898, arrivals 145/164. -/
theorem cell7_arrivals :
    iter 145 545754898 = 1 ∧ iter 164 4911794081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545754898 ↔ P 4911794081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 545754898 ≠ iter k 4911794081 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3701: u = 419 + 3701*512 = 1895331, B = 1091710738, arrivals 176/108. -/
theorem cell8_arrivals :
    iter 176 1091710738 = 1 ∧ iter 108 9825396641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091710738 ↔ P 9825396641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 1091710738 = iter 175 9825396641 := by
  decide +kernel
/-- Cell 9 at j = 3701: u = 675 + 3701*1024 = 3790499, B = 2183327506, arrivals 177/93. -/
theorem cell9_arrivals :
    iter 177 2183327506 = 1 ∧ iter 93 19649947553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2183327506 ↔ P 19649947553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2183327506 = iter 176 19649947553 := by
  decide +kernel
/-- Cell 10 at j = 3701: u = 163 + 3701*2048 = 7579811, B = 4365971218, arrivals 167/167. -/
theorem cell10_arrivals :
    iter 167 4365971218 = 1 ∧ iter 167 39293740961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4365971218 ↔ P 39293740961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 45, value 11682074. -/
theorem cell10_meet : iter 45 4365971218 = iter 45 39293740961 := by
  decide +kernel
/-- Cell 11 at j = 3701: u = 1187 + 3701*4096 = 15160483, B = 8732438290, arrivals 168/179. -/
theorem cell11_arrivals :
    iter 168 8732438290 = 1 ∧ iter 179 78591944609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8732438290 ↔ P 78591944609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8732438290 ≠ iter k 78591944609 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3701: u = 7331 + 3701*8192 = 30325923, B = 17467731730, arrivals 253/180. -/
theorem cell12_arrivals :
    iter 253 17467731730 = 1 ∧ iter 180 157209585569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17467731730 ↔ P 157209585569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17467731730 ≠ iter k 157209585569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3701: u = 3235 + 3701*16384 = 60640419, B = 34928881426, arrivals 254/165. -/
theorem cell13_arrivals :
    iter 254 34928881426 = 1 ∧ iter 165 314359932833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34928881426 ↔ P 314359932833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34928881426 ≠ iter k 314359932833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3701: u = 11427 + 3701*32768 = 121285795, B = 69860618002, arrivals 228/228. -/
theorem cell14_arrivals :
    iter 228 69860618002 = 1 ∧ iter 228 628745562017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69860618002 ↔ P 628745562017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 39, value 3987770879. -/
theorem cell14_meet : iter 39 69860618002 = iter 39 628745562017 := by
  decide +kernel
/-- Cell 16 at j = 3701: u = 27811 + 3701*131072 = 485125283, B = 279432163090, arrivals 173/184. -/
theorem cell16_arrivals :
    iter 173 279432163090 = 1 ∧ iter 184 2514889467809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279432163090 ↔ P 2514889467809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 279432163090 ≠ iter k 2514889467809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3701: u = 224419 + 3701*262144 = 970419363, B = 558961553170, arrivals 101/185. -/
theorem cell17_arrivals :
    iter 101 558961553170 = 1 ∧ iter 185 5030653978529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558961553170 ↔ P 5030653978529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 558961553170 = iter 184 5030653978529 := by
  decide +kernel
/-- Cell 18 at j = 3701: u = 93347 + 3701*524288 = 1940483235, B = 1117718343442, arrivals 175/254. -/
theorem cell18_arrivals :
    iter 175 1117718343442 = 1 ∧ iter 254 10059465090977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1117718343442 ↔ P 10059465090977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1117718343442 ≠ iter k 10059465090977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3701: u = 409824419 + 3701*452984832 = 1676906687651, B = 965898252087058, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 965898252087058 = 1 ∧ iter 237 8693084268783521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965898252087058 ↔ P 8693084268783521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 21271306034. -/
theorem cell28_meet : iter 44 965898252087058 = iter 44 8693084268783521 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3701: [0, 4, 7, 11, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4263634 ≠ iter k 38372705 ∧
    iter k 68227858 ≠ iter k 614050721 ∧
    iter k 545754898 ≠ iter k 4911794081 ∧
    iter k 8732438290 ≠ iter k 78591944609 ∧
    iter k 17467731730 ≠ iter k 157209585569 ∧
    iter k 34928881426 ≠ iter k 314359932833 ∧
    iter k 279432163090 ≠ iter k 2514889467809 ∧
    iter k 1117718343442 ≠ iter k 10059465090977 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3701

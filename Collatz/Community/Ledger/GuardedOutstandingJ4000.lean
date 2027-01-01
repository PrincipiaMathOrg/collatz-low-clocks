set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4000.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4000, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4000 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4000.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4000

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










/-- Cell 0 at j = 4000: u = 0 + 4000*2 = 8000, B = 4608082, arrivals 127/165. -/
theorem cell0_arrivals :
    iter 127 4608082 = 1 ∧ iter 165 41472737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4608082 ↔ P 41472737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4608082 = iter 164 41472737 := by
  decide +kernel
/-- Cell 1 at j = 4000: u = 1 + 4000*4 = 16001, B = 9216658, arrivals 147/166. -/
theorem cell1_arrivals :
    iter 147 9216658 = 1 ∧ iter 166 82949921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9216658 ↔ P 82949921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9216658 ≠ iter k 82949921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4000: u = 7 + 4000*8 = 32007, B = 18436114, arrivals 167/213. -/
theorem cell2_arrivals :
    iter 167 18436114 = 1 ∧ iter 213 165925025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18436114 ↔ P 165925025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 18436114 = iter 212 165925025 := by
  decide +kernel
/-- Cell 3 at j = 4000: u = 11 + 4000*16 = 64011, B = 36870418, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 36870418 = 1 ∧ iter 125 331833761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36870418 ↔ P 331833761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 415730. -/
theorem cell3_meet : iter 35 36870418 = iter 35 331833761 := by
  decide +kernel
/-- Cell 4 at j = 4000: u = 19 + 4000*32 = 128019, B = 73739026, arrivals 215/169. -/
theorem cell4_arrivals :
    iter 215 73739026 = 1 ∧ iter 169 663651233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73739026 ↔ P 663651233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 214, value 2. -/
theorem cell4_meet : iter 214 73739026 = iter 214 663651233 := by
  decide +kernel
/-- Cell 5 at j = 4000: u = 3 + 4000*64 = 256003, B = 147457810, arrivals 170/170. -/
theorem cell5_arrivals :
    iter 170 147457810 = 1 ∧ iter 170 1327120289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147457810 ↔ P 1327120289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 126114995. -/
theorem cell5_meet : iter 24 147457810 = iter 24 1327120289 := by
  decide +kernel
/-- Cell 6 at j = 4000: u = 99 + 4000*128 = 512099, B = 294969106, arrivals 190/190. -/
theorem cell6_arrivals :
    iter 190 294969106 = 1 ∧ iter 190 2654721953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294969106 ↔ P 2654721953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 10511489. -/
theorem cell6_meet : iter 27 294969106 = iter 27 2654721953 := by
  decide +kernel
/-- Cell 7 at j = 4000: u = 35 + 4000*256 = 1024035, B = 589844242, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 589844242 = 1 ∧ iter 107 5308598177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589844242 ↔ P 5308598177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59051027. -/
theorem cell7_meet : iter 16 589844242 = iter 16 5308598177 := by
  decide +kernel
/-- Cell 8 at j = 4000: u = 419 + 4000*512 = 2048419, B = 1179889426, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1179889426 = 1 ∧ iter 146 10619004833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179889426 ↔ P 10619004833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 88591628. -/
theorem cell8_meet : iter 18 1179889426 = iter 18 10619004833 := by
  decide +kernel
/-- Cell 9 at j = 4000: u = 675 + 4000*1024 = 4096675, B = 2359684882, arrivals 128/215. -/
theorem cell9_arrivals :
    iter 128 2359684882 = 1 ∧ iter 215 21237163937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2359684882 ↔ P 21237163937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2359684882 ≠ iter k 21237163937 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4000: u = 163 + 4000*2048 = 8192163, B = 4718685970, arrivals 83/167. -/
theorem cell10_arrivals :
    iter 83 4718685970 = 1 ∧ iter 167 42468173729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4718685970 ↔ P 42468173729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4718685970 = iter 166 42468173729 := by
  decide +kernel
/-- Cell 11 at j = 4000: u = 1187 + 4000*4096 = 16385187, B = 9437867794, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9437867794 = 1 ∧ iter 176 84940810145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9437867794 ↔ P 84940810145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 5326805. -/
theorem cell11_meet : iter 52 9437867794 = iter 52 84940810145 := by
  decide +kernel
/-- Cell 12 at j = 4000: u = 7331 + 4000*8192 = 32775331, B = 18878590738, arrivals 158/234. -/
theorem cell12_arrivals :
    iter 158 18878590738 = 1 ∧ iter 234 169907316641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18878590738 ↔ P 169907316641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 18878590738 = iter 233 169907316641 := by
  decide +kernel
/-- Cell 13 at j = 4000: u = 3235 + 4000*16384 = 65539235, B = 37750599442, arrivals 135/178. -/
theorem cell13_arrivals :
    iter 135 37750599442 = 1 ∧ iter 178 339755394977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37750599442 ↔ P 339755394977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37750599442 ≠ iter k 339755394977 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4000: u = 11427 + 4000*32768 = 131083427, B = 75504054034, arrivals 160/220. -/
theorem cell14_arrivals :
    iter 160 75504054034 = 1 ∧ iter 220 679536486305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75504054034 ↔ P 679536486305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 219, value 2. -/
theorem cell14_meet : iter 219 75504054034 = iter 219 679536486305 := by
  decide +kernel
/-- Cell 16 at j = 4000: u = 27811 + 4000*131072 = 524315811, B = 302005907218, arrivals 181/227. -/
theorem cell16_arrivals :
    iter 181 302005907218 = 1 ∧ iter 227 2718053164961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302005907218 ↔ P 2718053164961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 302005907218 = iter 226 2718053164961 := by
  decide +kernel
/-- Cell 17 at j = 4000: u = 224419 + 4000*262144 = 1048800419, B = 604109041426, arrivals 117/201. -/
theorem cell17_arrivals :
    iter 117 604109041426 = 1 ∧ iter 201 5436981372833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604109041426 ↔ P 5436981372833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 604109041426 = iter 200 5436981372833 := by
  decide +kernel
/-- Cell 18 at j = 4000: u = 93347 + 4000*524288 = 2097245347, B = 1208013319954, arrivals 183/313. -/
theorem cell18_arrivals :
    iter 183 1208013319954 = 1 ∧ iter 313 10872119879585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208013319954 ↔ P 10872119879585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 312, value 2. -/
theorem cell18_meet : iter 312 1208013319954 = iter 312 10872119879585 := by
  decide +kernel
/-- Cell 28 at j = 4000: u = 409824419 + 4000*452984832 = 1812349152419, B = 1043913111793426, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 1043913111793426 = 1 ∧ iter 161 9395218006140833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043913111793426 ↔ P 9395218006140833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 183914984630. -/
theorem cell28_meet : iter 41 1043913111793426 = iter 41 9395218006140833 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 4000: [1, 9, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9216658 ≠ iter k 82949921 ∧
    iter k 2359684882 ≠ iter k 21237163937 ∧
    iter k 37750599442 ≠ iter k 339755394977 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ4000

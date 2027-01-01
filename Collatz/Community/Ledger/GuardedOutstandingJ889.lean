set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 889.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 889, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 889 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 889.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ889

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










/-- Cell 0 at j = 889: u = 0 + 889*2 = 1778, B = 1024210, arrivals 101/71. -/
theorem cell0_arrivals :
    iter 101 1024210 = 1 ∧ iter 71 9217889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024210 ↔ P 9217889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 1024210 = iter 100 9217889 := by
  decide +kernel
/-- Cell 1 at j = 889: u = 1 + 889*4 = 3557, B = 2048914, arrivals 102/167. -/
theorem cell1_arrivals :
    iter 102 2048914 = 1 ∧ iter 167 18440225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2048914 ↔ P 18440225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2048914 ≠ iter k 18440225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 889: u = 7 + 889*8 = 7119, B = 4100626, arrivals 57/122. -/
theorem cell2_arrivals :
    iter 57 4100626 = 1 ∧ iter 122 36905633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4100626 ↔ P 36905633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4100626 ≠ iter k 36905633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 889: u = 11 + 889*16 = 14235, B = 8199442, arrivals 142/169. -/
theorem cell3_arrivals :
    iter 142 8199442 = 1 ∧ iter 169 73794977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8199442 ↔ P 73794977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8199442 ≠ iter k 73794977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 889: u = 19 + 889*32 = 28467, B = 16397074, arrivals 78/132. -/
theorem cell4_arrivals :
    iter 78 16397074 = 1 ∧ iter 132 147573665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16397074 ↔ P 147573665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 16397074 = iter 131 147573665 := by
  decide +kernel
/-- Cell 5 at j = 889: u = 3 + 889*64 = 56899, B = 32773906, arrivals 190/128. -/
theorem cell5_arrivals :
    iter 190 32773906 = 1 ∧ iter 128 294965153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32773906 ↔ P 294965153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 189, value 2. -/
theorem cell5_meet : iter 189 32773906 = iter 189 294965153 := by
  decide +kernel
/-- Cell 6 at j = 889: u = 99 + 889*128 = 113891, B = 65601298, arrivals 77/77. -/
theorem cell6_arrivals :
    iter 77 65601298 = 1 ∧ iter 77 590411681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65601298 ↔ P 590411681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 7388480. -/
theorem cell6_meet : iter 19 65601298 = iter 19 590411681 := by
  decide +kernel
/-- Cell 7 at j = 889: u = 35 + 889*256 = 227619, B = 131108626, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 131108626 = 1 ∧ iter 127 1179977633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131108626 ↔ P 1179977633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 19688501. -/
theorem cell7_meet : iter 17 131108626 = iter 17 1179977633 := by
  decide +kernel
/-- Cell 8 at j = 889: u = 419 + 889*512 = 455587, B = 262418194, arrivals 220/128. -/
theorem cell8_arrivals :
    iter 220 262418194 = 1 ∧ iter 128 2361763745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262418194 ↔ P 2361763745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 219, value 2. -/
theorem cell8_meet : iter 219 262418194 = iter 219 2361763745 := by
  decide +kernel
/-- Cell 9 at j = 889: u = 675 + 889*1024 = 911011, B = 524742418, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 524742418 = 1 ∧ iter 129 4722681761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524742418 ↔ P 4722681761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 29252. -/
theorem cell9_meet : iter 49 524742418 = iter 49 4722681761 := by
  decide +kernel
/-- Cell 10 at j = 889: u = 163 + 889*2048 = 1820835, B = 1048801042, arrivals 176/111. -/
theorem cell10_arrivals :
    iter 176 1048801042 = 1 ∧ iter 111 9439209377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1048801042 ↔ P 9439209377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1048801042 ≠ iter k 9439209377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 889: u = 1187 + 889*4096 = 3642531, B = 2098097938, arrivals 177/177. -/
theorem cell11_arrivals :
    iter 177 2098097938 = 1 ∧ iter 177 18882881441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2098097938 ↔ P 18882881441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 33230045. -/
theorem cell11_meet : iter 25 2098097938 = iter 25 18882881441 := by
  decide +kernel
/-- Cell 12 at j = 889: u = 7331 + 889*8192 = 7290019, B = 4199051026, arrivals 140/167. -/
theorem cell12_arrivals :
    iter 140 4199051026 = 1 ∧ iter 167 37791459233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4199051026 ↔ P 37791459233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4199051026 ≠ iter k 37791459233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 889: u = 3235 + 889*16384 = 14568611, B = 8391520018, arrivals 136/179. -/
theorem cell13_arrivals :
    iter 136 8391520018 = 1 ∧ iter 179 75523680161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8391520018 ↔ P 75523680161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8391520018 ≠ iter k 75523680161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 889: u = 11427 + 889*32768 = 29142179, B = 16785895186, arrivals 180/256. -/
theorem cell14_arrivals :
    iter 180 16785895186 = 1 ∧ iter 256 151073056673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16785895186 ↔ P 151073056673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 255, value 2. -/
theorem cell14_meet : iter 255 16785895186 = iter 255 151073056673 := by
  decide +kernel
/-- Cell 16 at j = 889: u = 27811 + 889*131072 = 116550819, B = 67133271826, arrivals 90/90. -/
theorem cell16_arrivals :
    iter 90 67133271826 = 1 ∧ iter 90 604199446433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67133271826 ↔ P 604199446433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 49840715. -/
theorem cell16_meet : iter 31 67133271826 = iter 31 604199446433 := by
  decide +kernel
/-- Cell 17 at j = 889: u = 224419 + 889*262144 = 233270435, B = 134363770642, arrivals 156/172. -/
theorem cell17_arrivals :
    iter 156 134363770642 = 1 ∧ iter 172 1209273935777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134363770642 ↔ P 1209273935777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 134363770642 = iter 171 1209273935777 := by
  decide +kernel
/-- Cell 18 at j = 889: u = 93347 + 889*524288 = 466185379, B = 268522778386, arrivals 157/211. -/
theorem cell18_arrivals :
    iter 157 268522778386 = 1 ∧ iter 211 2416705005473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268522778386 ↔ P 2416705005473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 268522778386 = iter 210 2416705005473 := by
  decide +kernel
/-- Cell 28 at j = 889: u = 409824419 + 889*452984832 = 403113340067, B = 232193283878674, arrivals 181/235. -/
theorem cell28_arrivals :
    iter 181 232193283878674 = 1 ∧ iter 235 2089739554908065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232193283878674 ↔ P 2089739554908065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 234, value 2. -/
theorem cell28_meet : iter 234 232193283878674 = iter 234 2089739554908065 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 889: [1, 2, 3, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2048914 ≠ iter k 18440225 ∧
    iter k 4100626 ≠ iter k 36905633 ∧
    iter k 8199442 ≠ iter k 73794977 ∧
    iter k 1048801042 ≠ iter k 9439209377 ∧
    iter k 4199051026 ≠ iter k 37791459233 ∧
    iter k 8391520018 ≠ iter k 75523680161 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ889

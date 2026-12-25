set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1909.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1909, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1909 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1909.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1909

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










/-- Cell 0 at j = 1909: u = 0 + 1909*2 = 3818, B = 2199250, arrivals 202/126. -/
theorem cell0_arrivals :
    iter 202 2199250 = 1 ∧ iter 126 19793249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2199250 ↔ P 19793249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 201, value 2. -/
theorem cell0_meet : iter 201 2199250 = iter 201 19793249 := by
  decide +kernel
/-- Cell 1 at j = 1909: u = 1 + 1909*4 = 7637, B = 4398994, arrivals 127/130. -/
theorem cell1_arrivals :
    iter 127 4398994 = 1 ∧ iter 130 39590945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4398994 ↔ P 39590945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4398994 ≠ iter k 39590945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1909: u = 7 + 1909*8 = 15279, B = 8800786, arrivals 128/101. -/
theorem cell2_arrivals :
    iter 128 8800786 = 1 ∧ iter 101 79207073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8800786 ↔ P 79207073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8800786 ≠ iter k 79207073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1909: u = 11 + 1909*16 = 30555, B = 17599762, arrivals 178/129. -/
theorem cell3_arrivals :
    iter 178 17599762 = 1 ∧ iter 129 158397857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17599762 ↔ P 158397857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17599762 ≠ iter k 158397857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1909: u = 19 + 1909*32 = 61107, B = 35197714, arrivals 206/160. -/
theorem cell4_arrivals :
    iter 206 35197714 = 1 ∧ iter 160 316779425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35197714 ↔ P 316779425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 205, value 2. -/
theorem cell4_meet : iter 205 35197714 = iter 205 316779425 := by
  decide +kernel
/-- Cell 5 at j = 1909: u = 3 + 1909*64 = 122179, B = 70375186, arrivals 131/150. -/
theorem cell5_arrivals :
    iter 131 70375186 = 1 ∧ iter 150 633376673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70375186 ↔ P 633376673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70375186 ≠ iter k 633376673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1909: u = 99 + 1909*128 = 244451, B = 140803858, arrivals 135/70. -/
theorem cell6_arrivals :
    iter 135 140803858 = 1 ∧ iter 70 1267234721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140803858 ↔ P 1267234721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 140803858 ≠ iter k 1267234721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1909: u = 35 + 1909*256 = 488739, B = 281513746, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 281513746 = 1 ∧ iter 152 2533623713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281513746 ↔ P 2533623713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 103, value 4844. -/
theorem cell7_meet : iter 103 281513746 = iter 103 2533623713 := by
  decide +kernel
/-- Cell 8 at j = 1909: u = 419 + 1909*512 = 977827, B = 563228434, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 563228434 = 1 ∧ iter 137 5069055905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563228434 ↔ P 5069055905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 13563326. -/
theorem cell8_meet : iter 45 563228434 = iter 45 5069055905 := by
  decide +kernel
/-- Cell 9 at j = 1909: u = 675 + 1909*1024 = 1955491, B = 1126362898, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 1126362898 = 1 ∧ iter 138 10137266081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1126362898 ↔ P 10137266081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 80277905. -/
theorem cell9_meet : iter 26 1126362898 = iter 26 10137266081 := by
  decide +kernel
/-- Cell 10 at j = 1909: u = 163 + 1909*2048 = 3909795, B = 2252042002, arrivals 136/136. -/
theorem cell10_arrivals :
    iter 136 2252042002 = 1 ∧ iter 136 20268378017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2252042002 ↔ P 20268378017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 44, value 446357. -/
theorem cell10_meet : iter 44 2252042002 = iter 44 20268378017 := by
  decide +kernel
/-- Cell 11 at j = 1909: u = 1187 + 1909*4096 = 7820451, B = 4504579858, arrivals 167/137. -/
theorem cell11_arrivals :
    iter 167 4504579858 = 1 ∧ iter 137 40541218721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4504579858 ↔ P 40541218721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 4504579858 = iter 166 40541218721 := by
  decide +kernel
/-- Cell 12 at j = 1909: u = 7331 + 1909*8192 = 15645859, B = 9012014866, arrivals 206/206. -/
theorem cell12_arrivals :
    iter 206 9012014866 = 1 ∧ iter 206 81108133793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9012014866 ↔ P 81108133793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 101, value 620102. -/
theorem cell12_meet : iter 101 9012014866 = iter 101 81108133793 := by
  decide +kernel
/-- Cell 13 at j = 1909: u = 3235 + 1909*16384 = 31280291, B = 18017447698, arrivals 158/169. -/
theorem cell13_arrivals :
    iter 158 18017447698 = 1 ∧ iter 169 162157029281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18017447698 ↔ P 162157029281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18017447698 ≠ iter k 162157029281 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1909: u = 11427 + 1909*32768 = 62565539, B = 36037750546, arrivals 216/216. -/
theorem cell14_arrivals :
    iter 216 36037750546 = 1 ∧ iter 216 324339754913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36037750546 ↔ P 324339754913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 104, value 310007. -/
theorem cell14_meet : iter 104 36037750546 = iter 104 324339754913 := by
  decide +kernel
/-- Cell 16 at j = 1909: u = 27811 + 1909*131072 = 250244259, B = 144140693266, arrivals 172/161. -/
theorem cell16_arrivals :
    iter 172 144140693266 = 1 ∧ iter 161 1297266239393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144140693266 ↔ P 1297266239393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 144140693266 ≠ iter k 1297266239393 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1909: u = 224419 + 1909*262144 = 500657315, B = 288378613522, arrivals 203/173. -/
theorem cell17_arrivals :
    iter 203 288378613522 = 1 ∧ iter 173 2595407521697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288378613522 ↔ P 2595407521697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 202, value 2. -/
theorem cell17_meet : iter 202 288378613522 = iter 202 2595407521697 := by
  decide +kernel
/-- Cell 18 at j = 1909: u = 93347 + 1909*524288 = 1000959139, B = 576552464146, arrivals 163/163. -/
theorem cell18_arrivals :
    iter 163 576552464146 = 1 ∧ iter 163 5188972177313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576552464146 ↔ P 5188972177313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 91, value 229322. -/
theorem cell18_meet : iter 91 576552464146 = iter 91 5188972177313 := by
  decide +kernel
/-- Cell 28 at j = 1909: u = 409824419 + 1909*452984832 = 865157868707, B = 498330932375314, arrivals 217/217. -/
theorem cell28_arrivals :
    iter 217 498330932375314 = 1 ∧ iter 217 4484978391377825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498330932375314 ↔ P 4484978391377825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 129, value 31043. -/
theorem cell28_meet : iter 129 498330932375314 = iter 129 4484978391377825 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1909: [1, 2, 3, 5, 6, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4398994 ≠ iter k 39590945 ∧
    iter k 8800786 ≠ iter k 79207073 ∧
    iter k 17599762 ≠ iter k 158397857 ∧
    iter k 70375186 ≠ iter k 633376673 ∧
    iter k 140803858 ≠ iter k 1267234721 ∧
    iter k 18017447698 ≠ iter k 162157029281 ∧
    iter k 144140693266 ≠ iter k 1297266239393 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1909

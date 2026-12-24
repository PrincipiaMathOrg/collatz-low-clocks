set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1614.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1614, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1614 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1614.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1614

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










/-- Cell 0 at j = 1614: u = 0 + 1614*2 = 3228, B = 1859410, arrivals 94/140. -/
theorem cell0_arrivals :
    iter 94 1859410 = 1 ∧ iter 140 16734689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1859410 ↔ P 16734689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 1859410 = iter 139 16734689 := by
  decide +kernel
/-- Cell 1 at j = 1614: u = 1 + 1614*4 = 6457, B = 3719314, arrivals 206/57. -/
theorem cell1_arrivals :
    iter 206 3719314 = 1 ∧ iter 57 33473825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3719314 ↔ P 33473825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3719314 ≠ iter k 33473825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1614: u = 7 + 1614*8 = 12919, B = 7441426, arrivals 96/134. -/
theorem cell2_arrivals :
    iter 96 7441426 = 1 ∧ iter 134 66972833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7441426 ↔ P 66972833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7441426 = iter 133 66972833 := by
  decide +kernel
/-- Cell 3 at j = 1614: u = 11 + 1614*16 = 25835, B = 14881042, arrivals 135/135. -/
theorem cell3_arrivals :
    iter 135 14881042 = 1 ∧ iter 135 133929377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14881042 ↔ P 133929377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 66, value 90812. -/
theorem cell3_meet : iter 66 14881042 = iter 66 133929377 := by
  decide +kernel
/-- Cell 4 at j = 1614: u = 19 + 1614*32 = 51667, B = 29760274, arrivals 79/98. -/
theorem cell4_arrivals :
    iter 79 29760274 = 1 ∧ iter 98 267842465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29760274 ↔ P 267842465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29760274 ≠ iter k 267842465 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1614: u = 3 + 1614*64 = 103299, B = 59500306, arrivals 99/99. -/
theorem cell5_arrivals :
    iter 99 59500306 = 1 ∧ iter 99 535502753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59500306 ↔ P 535502753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 77, value 533. -/
theorem cell5_meet : iter 77 59500306 = iter 77 535502753 := by
  decide +kernel
/-- Cell 6 at j = 1614: u = 99 + 1614*128 = 206691, B = 119054098, arrivals 111/176. -/
theorem cell6_arrivals :
    iter 111 119054098 = 1 ∧ iter 176 1071486881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119054098 ↔ P 1071486881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 119054098 ≠ iter k 1071486881 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1614: u = 35 + 1614*256 = 413219, B = 238014226, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 238014226 = 1 ∧ iter 131 2142128033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238014226 ↔ P 2142128033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 3350855. -/
theorem cell7_meet : iter 22 238014226 = iter 22 2142128033 := by
  decide +kernel
/-- Cell 8 at j = 1614: u = 419 + 1614*512 = 826787, B = 476229394, arrivals 140/140. -/
theorem cell8_arrivals :
    iter 140 476229394 = 1 ∧ iter 140 4286064545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476229394 ↔ P 4286064545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 53636303. -/
theorem cell8_meet : iter 19 476229394 = iter 19 4286064545 := by
  decide +kernel
/-- Cell 9 at j = 1614: u = 675 + 1614*1024 = 1653411, B = 952364818, arrivals 103/217. -/
theorem cell9_arrivals :
    iter 103 952364818 = 1 ∧ iter 217 8571283361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952364818 ↔ P 8571283361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 216, value 2. -/
theorem cell9_meet : iter 216 952364818 = iter 216 8571283361 := by
  decide +kernel
/-- Cell 10 at j = 1614: u = 163 + 1614*2048 = 3305635, B = 1904045842, arrivals 188/207. -/
theorem cell10_arrivals :
    iter 188 1904045842 = 1 ∧ iter 207 17136412577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1904045842 ↔ P 17136412577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1904045842 ≠ iter k 17136412577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1614: u = 1187 + 1614*4096 = 6612131, B = 3808587538, arrivals 216/216. -/
theorem cell11_arrivals :
    iter 216 3808587538 = 1 ∧ iter 216 34277287841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3808587538 ↔ P 34277287841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 11310203. -/
theorem cell11_meet : iter 29 3808587538 = iter 29 34277287841 := by
  decide +kernel
/-- Cell 12 at j = 1614: u = 7331 + 1614*8192 = 13229219, B = 7620030226, arrivals 106/106. -/
theorem cell12_arrivals :
    iter 106 7620030226 = 1 ∧ iter 106 68580272033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7620030226 ↔ P 68580272033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 36, value 1591094. -/
theorem cell12_meet : iter 36 7620030226 = iter 36 68580272033 := by
  decide +kernel
/-- Cell 13 at j = 1614: u = 3235 + 1614*16384 = 26447011, B = 15233478418, arrivals 107/275. -/
theorem cell13_arrivals :
    iter 107 15233478418 = 1 ∧ iter 275 137101305761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15233478418 ↔ P 137101305761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 274, value 2. -/
theorem cell13_meet : iter 274 15233478418 = iter 274 137101305761 := by
  decide +kernel
/-- Cell 14 at j = 1614: u = 11427 + 1614*32768 = 52898979, B = 30469811986, arrivals 108/211. -/
theorem cell14_arrivals :
    iter 108 30469811986 = 1 ∧ iter 211 274228307873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30469811986 ↔ P 274228307873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30469811986 ≠ iter k 274228307873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1614: u = 27811 + 1614*131072 = 211578019, B = 121868939026, arrivals 110/110. -/
theorem cell16_arrivals :
    iter 110 121868939026 = 1 ∧ iter 110 1096820451233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121868939026 ↔ P 1096820451233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 42941360. -/
theorem cell16_meet : iter 40 121868939026 = iter 40 1096820451233 := by
  decide +kernel
/-- Cell 17 at j = 1614: u = 224419 + 1614*262144 = 423324835, B = 243835105042, arrivals 149/279. -/
theorem cell17_arrivals :
    iter 149 243835105042 = 1 ∧ iter 279 2194515945377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243835105042 ↔ P 2194515945377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 278, value 2. -/
theorem cell17_meet : iter 278 243835105042 = iter 278 2194515945377 := by
  decide +kernel
/-- Cell 18 at j = 1614: u = 93347 + 1614*524288 = 846294179, B = 487465447186, arrivals 196/142. -/
theorem cell18_arrivals :
    iter 196 487465447186 = 1 ∧ iter 142 4387189024673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487465447186 ↔ P 4387189024673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 195, value 2. -/
theorem cell18_meet : iter 195 487465447186 = iter 195 4387189024673 := by
  decide +kernel
/-- Cell 28 at j = 1614: u = 409824419 + 1614*452984832 = 731527343267, B = 421359749721874, arrivals 296/258. -/
theorem cell28_arrivals :
    iter 296 421359749721874 = 1 ∧ iter 258 3792237747496865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421359749721874 ↔ P 3792237747496865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 295, value 2. -/
theorem cell28_meet : iter 295 421359749721874 = iter 295 3792237747496865 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1614: [1, 4, 6, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3719314 ≠ iter k 33473825 ∧
    iter k 29760274 ≠ iter k 267842465 ∧
    iter k 119054098 ≠ iter k 1071486881 ∧
    iter k 1904045842 ≠ iter k 17136412577 ∧
    iter k 30469811986 ≠ iter k 274228307873 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1614

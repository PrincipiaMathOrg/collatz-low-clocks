set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1368.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1368, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1368 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1368.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1368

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










/-- Cell 0 at j = 1368: u = 0 + 1368*2 = 2736, B = 1576018, arrivals 62/192. -/
theorem cell0_arrivals :
    iter 62 1576018 = 1 ∧ iter 192 14184161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1576018 ↔ P 14184161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 191, value 2. -/
theorem cell0_meet : iter 191 1576018 = iter 191 14184161 := by
  decide +kernel
/-- Cell 1 at j = 1368: u = 1 + 1368*4 = 5473, B = 3152530, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 3152530 = 1 ∧ iter 101 28372769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3152530 ↔ P 28372769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 84260. -/
theorem cell1_meet : iter 29 3152530 = iter 29 28372769 := by
  decide +kernel
/-- Cell 2 at j = 1368: u = 7 + 1368*8 = 10951, B = 6307858, arrivals 72/118. -/
theorem cell2_arrivals :
    iter 72 6307858 = 1 ∧ iter 118 56770721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6307858 ↔ P 56770721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 117, value 2. -/
theorem cell2_meet : iter 117 6307858 = iter 117 56770721 := by
  decide +kernel
/-- Cell 3 at j = 1368: u = 11 + 1368*16 = 21899, B = 12613906, arrivals 119/87. -/
theorem cell3_arrivals :
    iter 119 12613906 = 1 ∧ iter 87 113525153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12613906 ↔ P 113525153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 2. -/
theorem cell3_meet : iter 118 12613906 = iter 118 113525153 := by
  decide +kernel
/-- Cell 4 at j = 1368: u = 19 + 1368*32 = 43795, B = 25226002, arrivals 66/158. -/
theorem cell4_arrivals :
    iter 66 25226002 = 1 ∧ iter 158 227034017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25226002 ↔ P 227034017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 25226002 = iter 157 227034017 := by
  decide +kernel
/-- Cell 5 at j = 1368: u = 3 + 1368*64 = 87555, B = 50431762, arrivals 197/124. -/
theorem cell5_arrivals :
    iter 197 50431762 = 1 ∧ iter 124 453885857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50431762 ↔ P 453885857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 50431762 ≠ iter k 453885857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1368: u = 99 + 1368*128 = 175203, B = 100917010, arrivals 76/106. -/
theorem cell6_arrivals :
    iter 76 100917010 = 1 ∧ iter 106 908253089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100917010 ↔ P 908253089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 105, value 2. -/
theorem cell6_meet : iter 105 100917010 = iter 105 908253089 := by
  decide +kernel
/-- Cell 7 at j = 1368: u = 35 + 1368*256 = 350243, B = 201740050, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 201740050 = 1 ∧ iter 91 1815660449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201740050 ↔ P 1815660449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20196785. -/
theorem cell7_meet : iter 16 201740050 = iter 16 1815660449 := by
  decide +kernel
/-- Cell 8 at j = 1368: u = 419 + 1368*512 = 700835, B = 403681042, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 403681042 = 1 ∧ iter 135 3633129377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403681042 ↔ P 3633129377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 30310265. -/
theorem cell8_meet : iter 18 403681042 = iter 18 3633129377 := by
  decide +kernel
/-- Cell 9 at j = 1368: u = 675 + 1368*1024 = 1401507, B = 807268114, arrivals 174/174. -/
theorem cell9_arrivals :
    iter 174 807268114 = 1 ∧ iter 174 7265413025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807268114 ↔ P 7265413025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 104, value 2315. -/
theorem cell9_meet : iter 104 807268114 = iter 104 7265413025 := by
  decide +kernel
/-- Cell 10 at j = 1368: u = 163 + 1368*2048 = 2801827, B = 1613852434, arrivals 129/267. -/
theorem cell10_arrivals :
    iter 129 1613852434 = 1 ∧ iter 267 14524671905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1613852434 ↔ P 14524671905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 266, value 2. -/
theorem cell10_meet : iter 266 1613852434 = iter 266 14524671905 := by
  decide +kernel
/-- Cell 11 at j = 1368: u = 1187 + 1368*4096 = 5604515, B = 3228200722, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 3228200722 = 1 ∧ iter 176 29053806497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3228200722 ↔ P 29053806497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 65, value 486425. -/
theorem cell11_meet : iter 65 3228200722 = iter 65 29053806497 := by
  decide +kernel
/-- Cell 12 at j = 1368: u = 7331 + 1368*8192 = 11213987, B = 6459256594, arrivals 128/139. -/
theorem cell12_arrivals :
    iter 128 6459256594 = 1 ∧ iter 139 58133309345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6459256594 ↔ P 58133309345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6459256594 ≠ iter k 58133309345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1368: u = 3235 + 1368*16384 = 22416547, B = 12911931154, arrivals 186/224. -/
theorem cell13_arrivals :
    iter 186 12911931154 = 1 ∧ iter 224 116207380385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12911931154 ↔ P 116207380385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 12911931154 = iter 223 116207380385 := by
  decide +kernel
/-- Cell 14 at j = 1368: u = 11427 + 1368*32768 = 44838051, B = 25826717458, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 25826717458 = 1 ∧ iter 187 232440457121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25826717458 ↔ P 232440457121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 70, value 9850448. -/
theorem cell14_meet : iter 70 25826717458 = iter 70 232440457121 := by
  decide +kernel
/-- Cell 16 at j = 1368: u = 27811 + 1368*131072 = 179334307, B = 103296560914, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 103296560914 = 1 ∧ iter 208 929669048225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103296560914 ↔ P 929669048225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 218383526. -/
theorem cell16_meet : iter 39 103296560914 = iter 39 929669048225 := by
  decide +kernel
/-- Cell 17 at j = 1368: u = 224419 + 1368*262144 = 358837411, B = 206690348818, arrivals 163/209. -/
theorem cell17_arrivals :
    iter 163 206690348818 = 1 ∧ iter 209 1860213139361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206690348818 ↔ P 1860213139361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 206690348818 = iter 208 1860213139361 := by
  decide +kernel
/-- Cell 18 at j = 1368: u = 93347 + 1368*524288 = 717319331, B = 413175934738, arrivals 102/229. -/
theorem cell18_arrivals :
    iter 102 413175934738 = 1 ∧ iter 229 3718583412641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413175934738 ↔ P 3718583412641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 413175934738 ≠ iter k 3718583412641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1368: u = 409824419 + 1368*452984832 = 620093074595, B = 357173610966802, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 357173610966802 = 1 ∧ iter 207 3214562498701217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357173610966802 ↔ P 3214562498701217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 83901719954. -/
theorem cell28_meet : iter 39 357173610966802 = iter 39 3214562498701217 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1368: [5, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 50431762 ≠ iter k 453885857 ∧
    iter k 6459256594 ≠ iter k 58133309345 ∧
    iter k 413175934738 ≠ iter k 3718583412641 :=
  ⟨cell5_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1368

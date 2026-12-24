set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1083.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1083, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1083 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1083.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1083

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










/-- Cell 0 at j = 1083: u = 0 + 1083*2 = 2166, B = 1247698, arrivals 76/106. -/
theorem cell0_arrivals :
    iter 76 1247698 = 1 ∧ iter 106 11229281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1247698 ↔ P 11229281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 1247698 = iter 105 11229281 := by
  decide +kernel
/-- Cell 1 at j = 1083: u = 1 + 1083*4 = 4333, B = 2495890, arrivals 88/107. -/
theorem cell1_arrivals :
    iter 88 2495890 = 1 ∧ iter 107 22463009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2495890 ↔ P 22463009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2495890 ≠ iter k 22463009 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1083: u = 7 + 1083*8 = 8671, B = 4994578, arrivals 116/181. -/
theorem cell2_arrivals :
    iter 116 4994578 = 1 ∧ iter 181 44951201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4994578 ↔ P 44951201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4994578 ≠ iter k 44951201 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1083: u = 11 + 1083*16 = 17339, B = 9987346, arrivals 109/128. -/
theorem cell3_arrivals :
    iter 109 9987346 = 1 ∧ iter 128 89886113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9987346 ↔ P 89886113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9987346 ≠ iter k 89886113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1083: u = 19 + 1083*32 = 34675, B = 19972882, arrivals 118/202. -/
theorem cell4_arrivals :
    iter 118 19972882 = 1 ∧ iter 202 179755937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19972882 ↔ P 179755937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 201, value 2. -/
theorem cell4_meet : iter 201 19972882 = iter 201 179755937 := by
  decide +kernel
/-- Cell 5 at j = 1083: u = 3 + 1083*64 = 69315, B = 39925522, arrivals 233/233. -/
theorem cell5_arrivals :
    iter 233 39925522 = 1 ∧ iter 233 359329697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39925522 ↔ P 359329697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 360551. -/
theorem cell5_meet : iter 48 39925522 = iter 48 359329697 := by
  decide +kernel
/-- Cell 6 at j = 1083: u = 99 + 1083*128 = 138723, B = 79904530, arrivals 166/185. -/
theorem cell6_arrivals :
    iter 166 79904530 = 1 ∧ iter 185 719140769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79904530 ↔ P 719140769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 79904530 ≠ iter k 719140769 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1083: u = 35 + 1083*256 = 277283, B = 159715090, arrivals 132/102. -/
theorem cell7_arrivals :
    iter 132 159715090 = 1 ∧ iter 102 1437435809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159715090 ↔ P 1437435809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 131, value 2. -/
theorem cell7_meet : iter 131 159715090 = iter 131 1437435809 := by
  decide +kernel
/-- Cell 8 at j = 1083: u = 419 + 1083*512 = 554915, B = 319631122, arrivals 114/187. -/
theorem cell8_arrivals :
    iter 114 319631122 = 1 ∧ iter 187 2876680097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319631122 ↔ P 2876680097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 319631122 ≠ iter k 2876680097 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1083: u = 675 + 1083*1024 = 1109667, B = 639168274, arrivals 199/99. -/
theorem cell9_arrivals :
    iter 199 639168274 = 1 ∧ iter 99 5752514465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639168274 ↔ P 5752514465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 198, value 2. -/
theorem cell9_meet : iter 198 639168274 = iter 198 5752514465 := by
  decide +kernel
/-- Cell 10 at j = 1083: u = 163 + 1083*2048 = 2218147, B = 1277652754, arrivals 100/162. -/
theorem cell10_arrivals :
    iter 100 1277652754 = 1 ∧ iter 162 11498874785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1277652754 ↔ P 11498874785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 1277652754 = iter 161 11498874785 := by
  decide +kernel
/-- Cell 11 at j = 1083: u = 1187 + 1083*4096 = 4437155, B = 2555801362, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 2555801362 = 1 ∧ iter 133 23002212257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2555801362 ↔ P 23002212257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 7328. -/
theorem cell11_meet : iter 104 2555801362 = iter 104 23002212257 := by
  decide +kernel
/-- Cell 12 at j = 1083: u = 7331 + 1083*8192 = 8879267, B = 5114457874, arrivals 186/118. -/
theorem cell12_arrivals :
    iter 186 5114457874 = 1 ∧ iter 118 46030120865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5114457874 ↔ P 46030120865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 5114457874 = iter 185 46030120865 := by
  decide +kernel
/-- Cell 13 at j = 1083: u = 3235 + 1083*16384 = 17747107, B = 10222333714, arrivals 154/103. -/
theorem cell13_arrivals :
    iter 154 10222333714 = 1 ∧ iter 103 92001003425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10222333714 ↔ P 92001003425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10222333714 ≠ iter k 92001003425 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1083: u = 11427 + 1083*32768 = 35499171, B = 20447522578, arrivals 166/174. -/
theorem cell14_arrivals :
    iter 166 20447522578 = 1 ∧ iter 174 184027703201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20447522578 ↔ P 184027703201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 20447522578 = iter 173 184027703201 := by
  decide +kernel
/-- Cell 16 at j = 1083: u = 27811 + 1083*131072 = 141978787, B = 81779781394, arrivals 92/92. -/
theorem cell16_arrivals :
    iter 92 81779781394 = 1 ∧ iter 92 736018032545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81779781394 ↔ P 736018032545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 161905322. -/
theorem cell16_meet : iter 28 81779781394 = iter 28 736018032545 := by
  decide +kernel
/-- Cell 17 at j = 1083: u = 224419 + 1083*262144 = 284126371, B = 163656789778, arrivals 107/123. -/
theorem cell17_arrivals :
    iter 107 163656789778 = 1 ∧ iter 123 1472911108001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163656789778 ↔ P 1472911108001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 122, value 2. -/
theorem cell17_meet : iter 122 163656789778 = iter 122 1472911108001 := by
  decide +kernel
/-- Cell 18 at j = 1083: u = 93347 + 1083*524288 = 567897251, B = 327108816658, arrivals 281/216. -/
theorem cell18_arrivals :
    iter 281 327108816658 = 1 ∧ iter 216 2943979349921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327108816658 ↔ P 2943979349921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 327108816658 ≠ iter k 2943979349921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1083: u = 409824419 + 1083*452984832 = 490992397475, B = 282811620945682, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 282811620945682 = 1 ∧ iter 213 2545304588511137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282811620945682 ↔ P 2545304588511137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 160, value 3179. -/
theorem cell28_meet : iter 160 282811620945682 = iter 160 2545304588511137 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1083: [1, 2, 3, 6, 8, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2495890 ≠ iter k 22463009 ∧
    iter k 4994578 ≠ iter k 44951201 ∧
    iter k 9987346 ≠ iter k 89886113 ∧
    iter k 79904530 ≠ iter k 719140769 ∧
    iter k 319631122 ≠ iter k 2876680097 ∧
    iter k 10222333714 ≠ iter k 92001003425 ∧
    iter k 327108816658 ≠ iter k 2943979349921 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1083

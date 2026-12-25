set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2067.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2067, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2067 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2067.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2067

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










/-- Cell 0 at j = 2067: u = 0 + 2067*2 = 4134, B = 2381266, arrivals 115/69. -/
theorem cell0_arrivals :
    iter 115 2381266 = 1 ∧ iter 69 21431393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2381266 ↔ P 21431393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 2381266 = iter 114 21431393 := by
  decide +kernel
/-- Cell 1 at j = 2067: u = 1 + 2067*4 = 8269, B = 4763026, arrivals 51/100. -/
theorem cell1_arrivals :
    iter 51 4763026 = 1 ∧ iter 100 42867233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4763026 ↔ P 42867233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4763026 ≠ iter k 42867233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2067: u = 7 + 2067*8 = 16543, B = 9528850, arrivals 117/101. -/
theorem cell2_arrivals :
    iter 117 9528850 = 1 ∧ iter 101 85759649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9528850 ↔ P 85759649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 116, value 2. -/
theorem cell2_meet : iter 116 9528850 = iter 116 85759649 := by
  decide +kernel
/-- Cell 3 at j = 2067: u = 11 + 2067*16 = 33083, B = 19055890, arrivals 102/102. -/
theorem cell3_arrivals :
    iter 102 19055890 = 1 ∧ iter 102 171503009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19055890 ↔ P 171503009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 73, value 911. -/
theorem cell3_meet : iter 73 19055890 = iter 73 171503009 := by
  decide +kernel
/-- Cell 4 at j = 2067: u = 19 + 2067*32 = 66163, B = 38109970, arrivals 119/176. -/
theorem cell4_arrivals :
    iter 119 38109970 = 1 ∧ iter 176 342989729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38109970 ↔ P 342989729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38109970 ≠ iter k 342989729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2067: u = 3 + 2067*64 = 132291, B = 76199698, arrivals 196/177. -/
theorem cell5_arrivals :
    iter 196 76199698 = 1 ∧ iter 177 685797281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76199698 ↔ P 685797281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76199698 ≠ iter k 685797281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2067: u = 99 + 2067*128 = 264675, B = 152452882, arrivals 186/132. -/
theorem cell6_arrivals :
    iter 186 152452882 = 1 ∧ iter 132 1372075937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152452882 ↔ P 1372075937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 185, value 2. -/
theorem cell6_meet : iter 185 152452882 = iter 185 1372075937 := by
  decide +kernel
/-- Cell 7 at j = 2067: u = 35 + 2067*256 = 529187, B = 304811794, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 304811794 = 1 ∧ iter 152 2743306145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304811794 ↔ P 2743306145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 102990143. -/
theorem cell7_meet : iter 19 304811794 = iter 19 2743306145 := by
  decide +kernel
/-- Cell 8 at j = 2067: u = 419 + 2067*512 = 1058723, B = 609824530, arrivals 161/107. -/
theorem cell8_arrivals :
    iter 161 609824530 = 1 ∧ iter 107 5488420769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609824530 ↔ P 5488420769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 160, value 2. -/
theorem cell8_meet : iter 160 609824530 = iter 160 5488420769 := by
  decide +kernel
/-- Cell 9 at j = 2067: u = 675 + 2067*1024 = 2117283, B = 1219555090, arrivals 105/173. -/
theorem cell9_arrivals :
    iter 105 1219555090 = 1 ∧ iter 173 10975995809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1219555090 ↔ P 10975995809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 172, value 2. -/
theorem cell9_meet : iter 172 1219555090 = iter 172 10975995809 := by
  decide +kernel
/-- Cell 10 at j = 2067: u = 163 + 2067*2048 = 4233379, B = 2438426386, arrivals 155/109. -/
theorem cell10_arrivals :
    iter 155 2438426386 = 1 ∧ iter 109 21945837473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2438426386 ↔ P 21945837473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2438426386 = iter 154 21945837473 := by
  decide +kernel
/-- Cell 11 at j = 2067: u = 1187 + 2067*4096 = 8467619, B = 4877348626, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 4877348626 = 1 ∧ iter 145 43896137633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4877348626 ↔ P 43896137633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 70, value 1860248. -/
theorem cell11_meet : iter 70 4877348626 = iter 70 43896137633 := by
  decide +kernel
/-- Cell 12 at j = 2067: u = 7331 + 2067*8192 = 16940195, B = 9757552402, arrivals 119/165. -/
theorem cell12_arrivals :
    iter 119 9757552402 = 1 ∧ iter 165 87817971617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9757552402 ↔ P 87817971617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 164, value 2. -/
theorem cell12_meet : iter 164 9757552402 = iter 164 87817971617 := by
  decide +kernel
/-- Cell 13 at j = 2067: u = 3235 + 2067*16384 = 33868963, B = 19508522770, arrivals 169/169. -/
theorem cell13_arrivals :
    iter 169 19508522770 = 1 ∧ iter 169 175576704929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19508522770 ↔ P 175576704929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 139197737. -/
theorem cell13_meet : iter 42 19508522770 = iter 42 175576704929 := by
  decide +kernel
/-- Cell 14 at j = 2067: u = 11427 + 2067*32768 = 67742883, B = 39019900690, arrivals 178/113. -/
theorem cell14_arrivals :
    iter 178 39019900690 = 1 ∧ iter 113 351179106209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39019900690 ↔ P 351179106209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39019900690 ≠ iter k 351179106209 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2067: u = 27811 + 2067*131072 = 270953635, B = 156069293842, arrivals 169/131. -/
theorem cell16_arrivals :
    iter 169 156069293842 = 1 ∧ iter 131 1404623644577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156069293842 ↔ P 1404623644577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 2. -/
theorem cell16_meet : iter 168 156069293842 = iter 168 1404623644577 := by
  decide +kernel
/-- Cell 17 at j = 2067: u = 224419 + 2067*262144 = 542076067, B = 312235814674, arrivals 143/181. -/
theorem cell17_arrivals :
    iter 143 312235814674 = 1 ∧ iter 181 2810122332065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312235814674 ↔ P 2810122332065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 2. -/
theorem cell17_meet : iter 180 312235814674 = iter 180 2810122332065 := by
  decide +kernel
/-- Cell 18 at j = 2067: u = 93347 + 2067*524288 = 1083796643, B = 624266866450, arrivals 163/209. -/
theorem cell18_arrivals :
    iter 163 624266866450 = 1 ∧ iter 209 5618401798049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624266866450 ↔ P 5618401798049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 624266866450 = iter 208 5618401798049 := by
  decide +kernel
/-- Cell 28 at j = 2067: u = 409824419 + 2067*452984832 = 936729472163, B = 539556175965970, arrivals 176/176. -/
theorem cell28_arrivals :
    iter 176 539556175965970 = 1 ∧ iter 176 4856005583693729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539556175965970 ↔ P 4856005583693729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 143, value 1496. -/
theorem cell28_meet : iter 143 539556175965970 = iter 143 4856005583693729 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2067: [1, 4, 5, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4763026 ≠ iter k 42867233 ∧
    iter k 38109970 ≠ iter k 342989729 ∧
    iter k 76199698 ≠ iter k 685797281 ∧
    iter k 39019900690 ≠ iter k 351179106209 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2067

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 182.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 182, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 182 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 182.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ182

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










/-- Cell 0 at j = 182: u = 0 + 182*2 = 364, B = 209746, arrivals 102/113. -/
theorem cell0_arrivals :
    iter 102 209746 = 1 ∧ iter 113 1887713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209746 ↔ P 1887713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 209746 ≠ iter k 1887713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 182: u = 1 + 182*4 = 729, B = 419986, arrivals 57/133. -/
theorem cell1_arrivals :
    iter 57 419986 = 1 ∧ iter 133 3779873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419986 ↔ P 3779873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 132, value 2. -/
theorem cell1_meet : iter 132 419986 = iter 132 3779873 := by
  decide +kernel
/-- Cell 2 at j = 182: u = 7 + 182*8 = 1463, B = 842770, arrivals 72/96. -/
theorem cell2_arrivals :
    iter 72 842770 = 1 ∧ iter 96 7584929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842770 ↔ P 7584929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 95, value 2. -/
theorem cell2_meet : iter 95 842770 = iter 95 7584929 := by
  decide +kernel
/-- Cell 3 at j = 182: u = 11 + 182*16 = 2923, B = 1683730, arrivals 105/105. -/
theorem cell3_arrivals :
    iter 105 1683730 = 1 ∧ iter 105 15153569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1683730 ↔ P 15153569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 82, value 344. -/
theorem cell3_meet : iter 82 1683730 = iter 82 15153569 := by
  decide +kernel
/-- Cell 4 at j = 182: u = 19 + 182*32 = 5843, B = 3365650, arrivals 74/79. -/
theorem cell4_arrivals :
    iter 74 3365650 = 1 ∧ iter 79 30290849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3365650 ↔ P 30290849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3365650 ≠ iter k 30290849 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 182: u = 3 + 182*64 = 11651, B = 6711058, arrivals 99/83. -/
theorem cell5_arrivals :
    iter 99 6711058 = 1 ∧ iter 83 60399521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6711058 ↔ P 60399521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 98, value 2. -/
theorem cell5_meet : iter 98 6711058 = iter 98 60399521 := by
  decide +kernel
/-- Cell 6 at j = 182: u = 99 + 182*128 = 23395, B = 13475602, arrivals 108/165. -/
theorem cell6_arrivals :
    iter 108 13475602 = 1 ∧ iter 165 121280417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13475602 ↔ P 121280417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 13475602 ≠ iter k 121280417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 182: u = 35 + 182*256 = 46627, B = 26857234, arrivals 139/166. -/
theorem cell7_arrivals :
    iter 139 26857234 = 1 ∧ iter 166 241715105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26857234 ↔ P 241715105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 26857234 ≠ iter k 241715105 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 182: u = 419 + 182*512 = 93603, B = 53915410, arrivals 129/110. -/
theorem cell8_arrivals :
    iter 129 53915410 = 1 ∧ iter 110 485238689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53915410 ↔ P 485238689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 53915410 ≠ iter k 485238689 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 182: u = 675 + 182*1024 = 187043, B = 107736850, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 107736850 = 1 ∧ iter 103 969631649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107736850 ↔ P 969631649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 57, value 153920. -/
theorem cell9_meet : iter 57 107736850 = iter 57 969631649 := by
  decide +kernel
/-- Cell 10 at j = 182: u = 163 + 182*2048 = 372899, B = 214789906, arrivals 104/234. -/
theorem cell10_arrivals :
    iter 104 214789906 = 1 ∧ iter 234 1933109153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214789906 ↔ P 1933109153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 233, value 2. -/
theorem cell10_meet : iter 233 214789906 = iter 233 1933109153 := by
  decide +kernel
/-- Cell 11 at j = 182: u = 1187 + 182*4096 = 746659, B = 430075666, arrivals 170/170. -/
theorem cell11_arrivals :
    iter 170 430075666 = 1 ∧ iter 170 3870680993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430075666 ↔ P 3870680993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 40457. -/
theorem cell11_meet : iter 53 430075666 = iter 53 3870680993 := by
  decide +kernel
/-- Cell 12 at j = 182: u = 7331 + 182*8192 = 1498275, B = 863006482, arrivals 106/166. -/
theorem cell12_arrivals :
    iter 106 863006482 = 1 ∧ iter 166 7767058337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863006482 ↔ P 7767058337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 863006482 = iter 165 7767058337 := by
  decide +kernel
/-- Cell 13 at j = 182: u = 3235 + 182*16384 = 2985123, B = 1719430930, arrivals 172/134. -/
theorem cell13_arrivals :
    iter 172 1719430930 = 1 ∧ iter 134 15474878369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1719430930 ↔ P 15474878369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 1719430930 = iter 171 15474878369 := by
  decide +kernel
/-- Cell 14 at j = 182: u = 11427 + 182*32768 = 5975203, B = 3441717010, arrivals 154/154. -/
theorem cell14_arrivals :
    iter 154 3441717010 = 1 ∧ iter 154 30975453089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3441717010 ↔ P 30975453089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 3111560. -/
theorem cell14_meet : iter 64 3441717010 = iter 64 30975453089 := by
  decide +kernel
/-- Cell 16 at j = 182: u = 27811 + 182*131072 = 23882915, B = 13756559122, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 13756559122 = 1 ∧ iter 118 123809032097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13756559122 ↔ P 123809032097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 15319604. -/
theorem cell16_meet : iter 32 13756559122 = iter 32 123809032097 := by
  decide +kernel
/-- Cell 17 at j = 182: u = 224419 + 182*262144 = 47934627, B = 27610345234, arrivals 149/138. -/
theorem cell17_arrivals :
    iter 149 27610345234 = 1 ∧ iter 138 248493107105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27610345234 ↔ P 248493107105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 27610345234 ≠ iter k 248493107105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 182: u = 93347 + 182*524288 = 95513763, B = 55015927570, arrivals 139/196. -/
theorem cell18_arrivals :
    iter 139 55015927570 = 1 ∧ iter 196 495143348129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55015927570 ↔ P 495143348129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 55015927570 ≠ iter k 495143348129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 182: u = 409824419 + 182*452984832 = 82853063843, B = 47723364773650, arrivals 128/193. -/
theorem cell28_arrivals :
    iter 128 47723364773650 = 1 ∧ iter 193 429510282962849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47723364773650 ↔ P 429510282962849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 47723364773650 ≠ iter k 429510282962849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 182: [0, 4, 6, 7, 8, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 209746 ≠ iter k 1887713 ∧
    iter k 3365650 ≠ iter k 30290849 ∧
    iter k 13475602 ≠ iter k 121280417 ∧
    iter k 26857234 ≠ iter k 241715105 ∧
    iter k 53915410 ≠ iter k 485238689 ∧
    iter k 27610345234 ≠ iter k 248493107105 ∧
    iter k 55015927570 ≠ iter k 495143348129 ∧
    iter k 47723364773650 ≠ iter k 429510282962849 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ182

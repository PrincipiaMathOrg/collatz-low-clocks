set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1316.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1316, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1316 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1316.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1316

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










/-- Cell 0 at j = 1316: u = 0 + 1316*2 = 2632, B = 1516114, arrivals 119/184. -/
theorem cell0_arrivals :
    iter 119 1516114 = 1 ∧ iter 184 13645025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1516114 ↔ P 13645025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1516114 ≠ iter k 13645025 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1316: u = 1 + 1316*4 = 5265, B = 3032722, arrivals 58/147. -/
theorem cell1_arrivals :
    iter 58 3032722 = 1 ∧ iter 147 27294497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3032722 ↔ P 27294497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3032722 ≠ iter k 27294497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1316: u = 7 + 1316*8 = 10535, B = 6068242, arrivals 59/143. -/
theorem cell2_arrivals :
    iter 59 6068242 = 1 ∧ iter 143 54614177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6068242 ↔ P 54614177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 6068242 = iter 142 54614177 := by
  decide +kernel
/-- Cell 3 at j = 1316: u = 11 + 1316*16 = 21067, B = 12134674, arrivals 160/187. -/
theorem cell3_arrivals :
    iter 160 12134674 = 1 ∧ iter 187 109212065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12134674 ↔ P 109212065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12134674 ≠ iter k 109212065 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1316: u = 19 + 1316*32 = 42131, B = 24267538, arrivals 93/93. -/
theorem cell4_arrivals :
    iter 93 24267538 = 1 ∧ iter 93 218407841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24267538 ↔ P 218407841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 2049887. -/
theorem cell4_meet : iter 21 24267538 = iter 21 218407841 := by
  decide +kernel
/-- Cell 5 at j = 1316: u = 3 + 1316*64 = 84227, B = 48514834, arrivals 151/86. -/
theorem cell5_arrivals :
    iter 151 48514834 = 1 ∧ iter 86 436633505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48514834 ↔ P 436633505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 48514834 ≠ iter k 436633505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1316: u = 99 + 1316*128 = 168547, B = 97083154, arrivals 190/144. -/
theorem cell6_arrivals :
    iter 190 97083154 = 1 ∧ iter 144 873748385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97083154 ↔ P 873748385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 97083154 = iter 189 873748385 := by
  decide +kernel
/-- Cell 7 at j = 1316: u = 35 + 1316*256 = 336931, B = 194072338, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 194072338 = 1 ∧ iter 153 1746651041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194072338 ↔ P 1746651041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19429148. -/
theorem cell7_meet : iter 16 194072338 = iter 16 1746651041 := by
  decide +kernel
/-- Cell 8 at j = 1316: u = 419 + 1316*512 = 674211, B = 388345618, arrivals 97/81. -/
theorem cell8_arrivals :
    iter 97 388345618 = 1 ∧ iter 81 3495110561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388345618 ↔ P 3495110561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 96, value 2. -/
theorem cell8_meet : iter 96 388345618 = iter 96 3495110561 := by
  decide +kernel
/-- Cell 9 at j = 1316: u = 675 + 1316*1024 = 1348259, B = 776597266, arrivals 239/82. -/
theorem cell9_arrivals :
    iter 239 776597266 = 1 ∧ iter 82 6989375393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776597266 ↔ P 6989375393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 776597266 ≠ iter k 6989375393 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1316: u = 163 + 1316*2048 = 2695331, B = 1552510738, arrivals 148/156. -/
theorem cell10_arrivals :
    iter 148 1552510738 = 1 ∧ iter 156 13972596641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1552510738 ↔ P 13972596641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 1552510738 = iter 155 13972596641 := by
  decide +kernel
/-- Cell 11 at j = 1316: u = 1187 + 1316*4096 = 5391523, B = 3105517330, arrivals 84/84. -/
theorem cell11_arrivals :
    iter 84 3105517330 = 1 ∧ iter 84 27949655969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3105517330 ↔ P 27949655969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 49185731. -/
theorem cell11_meet : iter 25 3105517330 = iter 25 27949655969 := by
  decide +kernel
/-- Cell 12 at j = 1316: u = 7331 + 1316*8192 = 10788003, B = 6213889810, arrivals 69/242. -/
theorem cell12_arrivals :
    iter 69 6213889810 = 1 ∧ iter 242 55925008289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6213889810 ↔ P 55925008289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6213889810 ≠ iter k 55925008289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1316: u = 3235 + 1316*16384 = 21564579, B = 12421197586, arrivals 197/216. -/
theorem cell13_arrivals :
    iter 197 12421197586 = 1 ∧ iter 216 111790778273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12421197586 ↔ P 111790778273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12421197586 ≠ iter k 111790778273 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1316: u = 11427 + 1316*32768 = 43134115, B = 24845250322, arrivals 187/171. -/
theorem cell14_arrivals :
    iter 187 24845250322 = 1 ∧ iter 171 223607252897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24845250322 ↔ P 223607252897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 186, value 2. -/
theorem cell14_meet : iter 186 24845250322 = iter 186 223607252897 := by
  decide +kernel
/-- Cell 16 at j = 1316: u = 27811 + 1316*131072 = 172518563, B = 99370692370, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 99370692370 = 1 ∧ iter 157 894336231329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99370692370 ↔ P 894336231329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 61, value 79856219. -/
theorem cell16_meet : iter 61 99370692370 = iter 61 894336231329 := by
  decide +kernel
/-- Cell 17 at j = 1316: u = 224419 + 1316*262144 = 345205923, B = 198838611730, arrivals 90/193. -/
theorem cell17_arrivals :
    iter 90 198838611730 = 1 ∧ iter 193 1789547505569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198838611730 ↔ P 1789547505569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 198838611730 ≠ iter k 1789547505569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1316: u = 93347 + 1316*524288 = 690056355, B = 397472460562, arrivals 229/164. -/
theorem cell18_arrivals :
    iter 229 397472460562 = 1 ∧ iter 164 3577252145057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397472460562 ↔ P 3577252145057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 397472460562 ≠ iter k 3577252145057 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1316: u = 409824419 + 1316*452984832 = 596537863331, B = 343605809278738, arrivals 253/234. -/
theorem cell28_arrivals :
    iter 253 343605809278738 = 1 ∧ iter 234 3092452283508641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343605809278738 ↔ P 3092452283508641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 343605809278738 ≠ iter k 3092452283508641 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1316: [0, 1, 3, 5, 9, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1516114 ≠ iter k 13645025 ∧
    iter k 3032722 ≠ iter k 27294497 ∧
    iter k 12134674 ≠ iter k 109212065 ∧
    iter k 48514834 ≠ iter k 436633505 ∧
    iter k 776597266 ≠ iter k 6989375393 ∧
    iter k 6213889810 ≠ iter k 55925008289 ∧
    iter k 12421197586 ≠ iter k 111790778273 ∧
    iter k 198838611730 ≠ iter k 1789547505569 ∧
    iter k 397472460562 ≠ iter k 3577252145057 ∧
    iter k 343605809278738 ≠ iter k 3092452283508641 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1316

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2290.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2290, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2290 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2290.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2290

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










/-- Cell 0 at j = 2290: u = 0 + 2290*2 = 4580, B = 2638162, arrivals 69/99. -/
theorem cell0_arrivals :
    iter 69 2638162 = 1 ∧ iter 99 23743457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2638162 ↔ P 23743457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 98, value 2. -/
theorem cell0_meet : iter 98 2638162 = iter 98 23743457 := by
  decide +kernel
/-- Cell 1 at j = 2290: u = 1 + 2290*4 = 9161, B = 5276818, arrivals 70/70. -/
theorem cell1_arrivals :
    iter 70 5276818 = 1 ∧ iter 70 47491361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5276818 ↔ P 47491361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 497. -/
theorem cell1_meet : iter 53 5276818 = iter 53 47491361 := by
  decide +kernel
/-- Cell 2 at j = 2290: u = 7 + 2290*8 = 18327, B = 10556434, arrivals 87/87. -/
theorem cell2_arrivals :
    iter 87 10556434 = 1 ∧ iter 87 95007905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10556434 ↔ P 95007905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 60, value 629. -/
theorem cell2_meet : iter 60 10556434 = iter 60 95007905 := by
  decide +kernel
/-- Cell 3 at j = 2290: u = 11 + 2290*16 = 36651, B = 21111058, arrivals 102/229. -/
theorem cell3_arrivals :
    iter 102 21111058 = 1 ∧ iter 229 189999521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21111058 ↔ P 189999521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21111058 ≠ iter k 189999521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2290: u = 19 + 2290*32 = 73299, B = 42220306, arrivals 135/127. -/
theorem cell4_arrivals :
    iter 135 42220306 = 1 ∧ iter 127 379982753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42220306 ↔ P 379982753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 134, value 2. -/
theorem cell4_meet : iter 134 42220306 = iter 134 379982753 := by
  decide +kernel
/-- Cell 5 at j = 2290: u = 3 + 2290*64 = 146563, B = 84420370, arrivals 158/104. -/
theorem cell5_arrivals :
    iter 158 84420370 = 1 ∧ iter 104 759783329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84420370 ↔ P 759783329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 84420370 = iter 157 759783329 := by
  decide +kernel
/-- Cell 6 at j = 2290: u = 99 + 2290*128 = 293219, B = 168894226, arrivals 91/129. -/
theorem cell6_arrivals :
    iter 91 168894226 = 1 ∧ iter 129 1520048033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168894226 ↔ P 1520048033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 168894226 = iter 128 1520048033 := by
  decide +kernel
/-- Cell 7 at j = 2290: u = 35 + 2290*256 = 586275, B = 337694482, arrivals 206/73. -/
theorem cell7_arrivals :
    iter 206 337694482 = 1 ∧ iter 73 3039250337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337694482 ↔ P 3039250337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 337694482 ≠ iter k 3039250337 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2290: u = 419 + 2290*512 = 1172899, B = 675589906, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 675589906 = 1 ∧ iter 139 6080309153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675589906 ↔ P 6080309153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 114134528. -/
theorem cell8_meet : iter 20 675589906 = iter 20 6080309153 := by
  decide +kernel
/-- Cell 9 at j = 2290: u = 675 + 2290*1024 = 2345635, B = 1351085842, arrivals 197/197. -/
theorem cell9_arrivals :
    iter 197 1351085842 = 1 ∧ iter 197 12159772577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1351085842 ↔ P 12159772577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 243744977. -/
theorem cell9_meet : iter 31 1351085842 = iter 31 12159772577 := by
  decide +kernel
/-- Cell 10 at j = 2290: u = 163 + 2290*2048 = 4690083, B = 2701487890, arrivals 198/198. -/
theorem cell10_arrivals :
    iter 198 2701487890 = 1 ∧ iter 198 24313391009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2701487890 ↔ P 24313391009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 72, value 257591. -/
theorem cell10_meet : iter 72 2701487890 = iter 72 24313391009 := by
  decide +kernel
/-- Cell 11 at j = 2290: u = 1187 + 2290*4096 = 9381027, B = 5403471634, arrivals 126/142. -/
theorem cell11_arrivals :
    iter 126 5403471634 = 1 ∧ iter 142 48631244705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5403471634 ↔ P 48631244705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 5403471634 = iter 141 48631244705 := by
  decide +kernel
/-- Cell 12 at j = 2290: u = 7331 + 2290*8192 = 18767011, B = 10809798418, arrivals 97/238. -/
theorem cell12_arrivals :
    iter 97 10809798418 = 1 ∧ iter 238 97288185761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10809798418 ↔ P 97288185761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10809798418 ≠ iter k 97288185761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2290: u = 3235 + 2290*16384 = 37522595, B = 21613014802, arrivals 182/182. -/
theorem cell13_arrivals :
    iter 182 21613014802 = 1 ∧ iter 182 194517133217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21613014802 ↔ P 194517133217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 1100351. -/
theorem cell13_meet : iter 84 21613014802 = iter 84 194517133217 := by
  decide +kernel
/-- Cell 14 at j = 2290: u = 11427 + 2290*32768 = 75050147, B = 43228884754, arrivals 156/156. -/
theorem cell14_arrivals :
    iter 156 43228884754 = 1 ∧ iter 156 389059962785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43228884754 ↔ P 389059962785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 73, value 2828. -/
theorem cell14_meet : iter 73 43228884754 = iter 73 389059962785 := by
  decide +kernel
/-- Cell 16 at j = 2290: u = 27811 + 2290*131072 = 300182691, B = 172905230098, arrivals 169/147. -/
theorem cell16_arrivals :
    iter 169 172905230098 = 1 ∧ iter 147 1556147070881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172905230098 ↔ P 1556147070881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 2. -/
theorem cell16_meet : iter 168 172905230098 = iter 168 1556147070881 := by
  decide +kernel
/-- Cell 17 at j = 2290: u = 224419 + 2290*262144 = 600534179, B = 345907687186, arrivals 140/289. -/
theorem cell17_arrivals :
    iter 140 345907687186 = 1 ∧ iter 289 3113169184673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345907687186 ↔ P 3113169184673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 345907687186 ≠ iter k 3113169184673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2290: u = 93347 + 2290*524288 = 1200712867, B = 691610611474, arrivals 117/290. -/
theorem cell18_arrivals :
    iter 117 691610611474 = 1 ∧ iter 290 6224495503265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691610611474 ↔ P 6224495503265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 691610611474 ≠ iter k 6224495503265 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2290: u = 409824419 + 2290*452984832 = 1037745089699, B = 597741171666706, arrivals 249/249. -/
theorem cell28_arrivals :
    iter 249 597741171666706 = 1 ∧ iter 249 5379670545000353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597741171666706 ↔ P 5379670545000353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 95, value 133733837. -/
theorem cell28_meet : iter 95 597741171666706 = iter 95 5379670545000353 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2290: [3, 7, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21111058 ≠ iter k 189999521 ∧
    iter k 337694482 ≠ iter k 3039250337 ∧
    iter k 10809798418 ≠ iter k 97288185761 ∧
    iter k 345907687186 ≠ iter k 3113169184673 ∧
    iter k 691610611474 ≠ iter k 6224495503265 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2290

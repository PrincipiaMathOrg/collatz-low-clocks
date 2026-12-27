set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2302.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2302, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2302 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2302.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2302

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










/-- Cell 0 at j = 2302: u = 0 + 2302*2 = 4604, B = 2651986, arrivals 234/169. -/
theorem cell0_arrivals :
    iter 234 2651986 = 1 ∧ iter 169 23867873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2651986 ↔ P 23867873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2651986 ≠ iter k 23867873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2302: u = 1 + 2302*4 = 9209, B = 5304466, arrivals 86/113. -/
theorem cell1_arrivals :
    iter 86 5304466 = 1 ∧ iter 113 47740193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5304466 ↔ P 47740193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5304466 ≠ iter k 47740193 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2302: u = 7 + 2302*8 = 18423, B = 10611730, arrivals 52/133. -/
theorem cell2_arrivals :
    iter 52 10611730 = 1 ∧ iter 133 95505569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10611730 ↔ P 95505569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10611730 ≠ iter k 95505569 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2302: u = 11 + 2302*16 = 36843, B = 21221650, arrivals 115/172. -/
theorem cell3_arrivals :
    iter 115 21221650 = 1 ∧ iter 172 190994849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21221650 ↔ P 190994849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21221650 ≠ iter k 190994849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2302: u = 19 + 2302*32 = 73683, B = 42441490, arrivals 116/146. -/
theorem cell4_arrivals :
    iter 116 42441490 = 1 ∧ iter 146 381973409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42441490 ↔ P 381973409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 42441490 = iter 145 381973409 := by
  decide +kernel
/-- Cell 5 at j = 2302: u = 3 + 2302*64 = 147331, B = 84862738, arrivals 193/231. -/
theorem cell5_arrivals :
    iter 193 84862738 = 1 ∧ iter 231 763764641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84862738 ↔ P 763764641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 230, value 2. -/
theorem cell5_meet : iter 230 84862738 = iter 230 763764641 := by
  decide +kernel
/-- Cell 6 at j = 2302: u = 99 + 2302*128 = 294755, B = 169778962, arrivals 91/91. -/
theorem cell6_arrivals :
    iter 91 169778962 = 1 ∧ iter 91 1528010657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169778962 ↔ P 1528010657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 151427. -/
theorem cell6_meet : iter 45 169778962 = iter 45 1528010657 := by
  decide +kernel
/-- Cell 7 at j = 2302: u = 35 + 2302*256 = 589347, B = 339463954, arrivals 241/92. -/
theorem cell7_arrivals :
    iter 241 339463954 = 1 ∧ iter 92 3055175585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339463954 ↔ P 3055175585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 339463954 ≠ iter k 3055175585 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2302: u = 419 + 2302*512 = 1179043, B = 679128850, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 679128850 = 1 ∧ iter 150 6112159649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679128850 ↔ P 6112159649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 76488266. -/
theorem cell8_meet : iter 19 679128850 = iter 19 6112159649 := by
  decide +kernel
/-- Cell 9 at j = 2302: u = 675 + 2302*1024 = 2357923, B = 1358163730, arrivals 159/159. -/
theorem cell9_arrivals :
    iter 159 1358163730 = 1 ∧ iter 159 12223473569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1358163730 ↔ P 12223473569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 6923. -/
theorem cell9_meet : iter 100 1358163730 = iter 100 12223473569 := by
  decide +kernel
/-- Cell 10 at j = 2302: u = 163 + 2302*2048 = 4714659, B = 2715643666, arrivals 95/244. -/
theorem cell10_arrivals :
    iter 95 2715643666 = 1 ∧ iter 244 24440792993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2715643666 ↔ P 24440792993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2715643666 ≠ iter k 24440792993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2302: u = 1187 + 2302*4096 = 9430179, B = 5431783186, arrivals 245/96. -/
theorem cell11_arrivals :
    iter 245 5431783186 = 1 ∧ iter 96 48886048673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5431783186 ↔ P 48886048673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5431783186 ≠ iter k 48886048673 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2302: u = 7331 + 2302*8192 = 18865315, B = 10866421522, arrivals 97/154. -/
theorem cell12_arrivals :
    iter 97 10866421522 = 1 ∧ iter 154 97797793697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10866421522 ↔ P 97797793697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10866421522 ≠ iter k 97797793697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2302: u = 3235 + 2302*16384 = 37719203, B = 21726261010, arrivals 239/163. -/
theorem cell13_arrivals :
    iter 239 21726261010 = 1 ∧ iter 163 195536349089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21726261010 ↔ P 195536349089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 238, value 2. -/
theorem cell13_meet : iter 238 21726261010 = iter 238 195536349089 := by
  decide +kernel
/-- Cell 14 at j = 2302: u = 11427 + 2302*32768 = 75443363, B = 43455377170, arrivals 202/202. -/
theorem cell14_arrivals :
    iter 202 43455377170 = 1 ∧ iter 202 391098394529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43455377170 ↔ P 391098394529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 111, value 974. -/
theorem cell14_meet : iter 111 43455377170 = iter 111 391098394529 := by
  decide +kernel
/-- Cell 16 at j = 2302: u = 27811 + 2302*131072 = 301755555, B = 173811199762, arrivals 166/166. -/
theorem cell16_arrivals :
    iter 166 173811199762 = 1 ∧ iter 166 1564300797857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173811199762 ↔ P 1564300797857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 135, value 371. -/
theorem cell16_meet : iter 135 173811199762 = iter 135 1564300797857 := by
  decide +kernel
/-- Cell 17 at j = 2302: u = 224419 + 2302*262144 = 603679907, B = 347719626514, arrivals 129/167. -/
theorem cell17_arrivals :
    iter 129 347719626514 = 1 ∧ iter 167 3129476638625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347719626514 ↔ P 3129476638625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 166, value 2. -/
theorem cell17_meet : iter 166 347719626514 = iter 166 3129476638625 := by
  decide +kernel
/-- Cell 18 at j = 2302: u = 93347 + 2302*524288 = 1207004323, B = 695234490130, arrivals 244/130. -/
theorem cell18_arrivals :
    iter 244 695234490130 = 1 ∧ iter 130 6257110411169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695234490130 ↔ P 6257110411169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 695234490130 = iter 243 6257110411169 := by
  decide +kernel
/-- Cell 28 at j = 2302: u = 409824419 + 2302*452984832 = 1043180907683, B = 600872202825490, arrivals 295/271. -/
theorem cell28_arrivals :
    iter 295 600872202825490 = 1 ∧ iter 271 5407849825429409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600872202825490 ↔ P 5407849825429409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 294, value 2. -/
theorem cell28_meet : iter 294 600872202825490 = iter 294 5407849825429409 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2302: [0, 1, 2, 3, 7, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2651986 ≠ iter k 23867873 ∧
    iter k 5304466 ≠ iter k 47740193 ∧
    iter k 10611730 ≠ iter k 95505569 ∧
    iter k 21221650 ≠ iter k 190994849 ∧
    iter k 339463954 ≠ iter k 3055175585 ∧
    iter k 2715643666 ≠ iter k 24440792993 ∧
    iter k 5431783186 ≠ iter k 48886048673 ∧
    iter k 10866421522 ≠ iter k 97797793697 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2302

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1430.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1430, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1430 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1430.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1430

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










/-- Cell 0 at j = 1430: u = 0 + 1430*2 = 2860, B = 1647442, arrivals 81/97. -/
theorem cell0_arrivals :
    iter 81 1647442 = 1 ∧ iter 97 14826977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1647442 ↔ P 14826977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 1647442 = iter 96 14826977 := by
  decide +kernel
/-- Cell 1 at j = 1430: u = 1 + 1430*4 = 5721, B = 3295378, arrivals 128/155. -/
theorem cell1_arrivals :
    iter 128 3295378 = 1 ∧ iter 155 29658401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3295378 ↔ P 29658401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3295378 ≠ iter k 29658401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1430: u = 7 + 1430*8 = 11447, B = 6593554, arrivals 83/145. -/
theorem cell2_arrivals :
    iter 83 6593554 = 1 ∧ iter 145 59341985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6593554 ↔ P 59341985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 6593554 = iter 144 59341985 := by
  decide +kernel
/-- Cell 3 at j = 1430: u = 11 + 1430*16 = 22891, B = 13185298, arrivals 127/100. -/
theorem cell3_arrivals :
    iter 127 13185298 = 1 ∧ iter 100 118667681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13185298 ↔ P 118667681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13185298 ≠ iter k 118667681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1430: u = 19 + 1430*32 = 45779, B = 26368786, arrivals 120/101. -/
theorem cell4_arrivals :
    iter 120 26368786 = 1 ∧ iter 101 237319073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26368786 ↔ P 237319073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26368786 ≠ iter k 237319073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1430: u = 3 + 1430*64 = 91523, B = 52717330, arrivals 102/86. -/
theorem cell5_arrivals :
    iter 102 52717330 = 1 ∧ iter 86 474455969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52717330 ↔ P 474455969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 101, value 2. -/
theorem cell5_meet : iter 101 52717330 = iter 101 474455969 := by
  decide +kernel
/-- Cell 6 at j = 1430: u = 99 + 1430*128 = 183139, B = 105488146, arrivals 160/225. -/
theorem cell6_arrivals :
    iter 160 105488146 = 1 ∧ iter 225 949393313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105488146 ↔ P 949393313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 105488146 ≠ iter k 949393313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1430: u = 35 + 1430*256 = 366115, B = 210882322, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 210882322 = 1 ∧ iter 104 1897940897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210882322 ↔ P 1897940897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 626249. -/
theorem cell7_meet : iter 29 210882322 = iter 29 1897940897 := by
  decide +kernel
/-- Cell 8 at j = 1430: u = 419 + 1430*512 = 732579, B = 421965586, arrivals 170/170. -/
theorem cell8_arrivals :
    iter 170 421965586 = 1 ∧ iter 170 3797690273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421965586 ↔ P 3797690273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 50, value 952643. -/
theorem cell8_meet : iter 50 421965586 = iter 50 3797690273 := by
  decide +kernel
/-- Cell 9 at j = 1430: u = 675 + 1430*1024 = 1464995, B = 843837202, arrivals 152/152. -/
theorem cell9_arrivals :
    iter 152 843837202 = 1 ∧ iter 152 7594534817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843837202 ↔ P 7594534817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 128, value 692. -/
theorem cell9_meet : iter 128 843837202 = iter 128 7594534817 := by
  decide +kernel
/-- Cell 10 at j = 1430: u = 163 + 1430*2048 = 2928803, B = 1686990610, arrivals 69/248. -/
theorem cell10_arrivals :
    iter 69 1686990610 = 1 ∧ iter 248 15182915489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1686990610 ↔ P 15182915489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1686990610 ≠ iter k 15182915489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1430: u = 1187 + 1430*4096 = 5858467, B = 3374477074, arrivals 119/138. -/
theorem cell11_arrivals :
    iter 119 3374477074 = 1 ∧ iter 138 30370293665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3374477074 ↔ P 30370293665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3374477074 ≠ iter k 30370293665 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1430: u = 7331 + 1430*8192 = 11721891, B = 6751809298, arrivals 166/166. -/
theorem cell12_arrivals :
    iter 166 6751809298 = 1 ∧ iter 166 60766283681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6751809298 ↔ P 60766283681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 82, value 16976. -/
theorem cell12_meet : iter 82 6751809298 = iter 82 60766283681 := by
  decide +kernel
/-- Cell 13 at j = 1430: u = 3235 + 1430*16384 = 23432355, B = 13497036562, arrivals 232/140. -/
theorem cell13_arrivals :
    iter 232 13497036562 = 1 ∧ iter 140 121473329057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13497036562 ↔ P 121473329057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 231, value 2. -/
theorem cell13_meet : iter 231 13497036562 = iter 231 121473329057 := by
  decide +kernel
/-- Cell 14 at j = 1430: u = 11427 + 1430*32768 = 46869667, B = 26996928274, arrivals 138/233. -/
theorem cell14_arrivals :
    iter 138 26996928274 = 1 ∧ iter 233 242972354465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26996928274 ↔ P 242972354465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26996928274 ≠ iter k 242972354465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1430: u = 27811 + 1430*131072 = 187460771, B = 107977404178, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 107977404178 = 1 ∧ iter 143 971796637601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107977404178 ↔ P 971796637601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 67638368. -/
theorem cell16_meet : iter 36 107977404178 = iter 36 971796637601 := by
  decide +kernel
/-- Cell 17 at j = 1430: u = 224419 + 1430*262144 = 375090339, B = 216052035346, arrivals 171/209. -/
theorem cell17_arrivals :
    iter 171 216052035346 = 1 ∧ iter 209 1944468318113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216052035346 ↔ P 1944468318113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 216052035346 = iter 208 1944468318113 := by
  decide +kernel
/-- Cell 18 at j = 1430: u = 93347 + 1430*524288 = 749825187, B = 431899307794, arrivals 145/199. -/
theorem cell18_arrivals :
    iter 145 431899307794 = 1 ∧ iter 199 3887093770145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431899307794 ↔ P 3887093770145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 431899307794 = iter 198 3887093770145 := by
  decide +kernel
/-- Cell 28 at j = 1430: u = 409824419 + 1430*452984832 = 648178134179, B = 373350605287186, arrivals 177/242. -/
theorem cell28_arrivals :
    iter 177 373350605287186 = 1 ∧ iter 242 3360155447584673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373350605287186 ↔ P 3360155447584673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 373350605287186 ≠ iter k 3360155447584673 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1430: [1, 3, 4, 6, 10, 11, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3295378 ≠ iter k 29658401 ∧
    iter k 13185298 ≠ iter k 118667681 ∧
    iter k 26368786 ≠ iter k 237319073 ∧
    iter k 105488146 ≠ iter k 949393313 ∧
    iter k 1686990610 ≠ iter k 15182915489 ∧
    iter k 3374477074 ≠ iter k 30370293665 ∧
    iter k 26996928274 ≠ iter k 242972354465 ∧
    iter k 373350605287186 ≠ iter k 3360155447584673 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1430

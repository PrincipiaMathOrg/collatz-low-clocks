set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3326.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3326, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3326 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3326.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3326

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










/-- Cell 0 at j = 3326: u = 0 + 3326*2 = 6652, B = 3831634, arrivals 141/114. -/
theorem cell0_arrivals :
    iter 141 3831634 = 1 ∧ iter 114 34484705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3831634 ↔ P 34484705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3831634 ≠ iter k 34484705 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3326: u = 1 + 3326*4 = 13305, B = 7663762, arrivals 161/85. -/
theorem cell1_arrivals :
    iter 161 7663762 = 1 ∧ iter 85 68973857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7663762 ↔ P 68973857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 7663762 = iter 160 68973857 := by
  decide +kernel
/-- Cell 2 at j = 3326: u = 7 + 3326*8 = 26615, B = 15330322, arrivals 78/170. -/
theorem cell2_arrivals :
    iter 78 15330322 = 1 ∧ iter 170 137972897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15330322 ↔ P 137972897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 15330322 = iter 169 137972897 := by
  decide +kernel
/-- Cell 3 at j = 3326: u = 11 + 3326*16 = 53227, B = 30658834, arrivals 90/171. -/
theorem cell3_arrivals :
    iter 90 30658834 = 1 ∧ iter 171 275929505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30658834 ↔ P 275929505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30658834 ≠ iter k 275929505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3326: u = 19 + 3326*32 = 106451, B = 61315858, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 61315858 = 1 ∧ iter 126 551842721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61315858 ↔ P 551842721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 34, value 4148192. -/
theorem cell4_meet : iter 34 61315858 = iter 34 551842721 := by
  decide +kernel
/-- Cell 5 at j = 3326: u = 3 + 3326*64 = 212867, B = 122611474, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 122611474 = 1 ∧ iter 92 1103503265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122611474 ↔ P 1103503265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 3277028. -/
theorem cell5_meet : iter 29 122611474 = iter 29 1103503265 := by
  decide +kernel
/-- Cell 6 at j = 3326: u = 99 + 3326*128 = 425827, B = 245276434, arrivals 147/93. -/
theorem cell6_arrivals :
    iter 147 245276434 = 1 ∧ iter 93 2207487905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245276434 ↔ P 2207487905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 245276434 = iter 146 2207487905 := by
  decide +kernel
/-- Cell 7 at j = 3326: u = 35 + 3326*256 = 851491, B = 490458898, arrivals 143/148. -/
theorem cell7_arrivals :
    iter 143 490458898 = 1 ∧ iter 148 4414130081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490458898 ↔ P 4414130081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 490458898 ≠ iter k 4414130081 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3326: u = 419 + 3326*512 = 1703331, B = 981118738, arrivals 214/214. -/
theorem cell8_arrivals :
    iter 214 981118738 = 1 ∧ iter 214 8830068641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981118738 ↔ P 8830068641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 110500490. -/
theorem cell8_meet : iter 19 981118738 = iter 19 8830068641 := by
  decide +kernel
/-- Cell 9 at j = 3326: u = 675 + 3326*1024 = 3406499, B = 1962143506, arrivals 145/150. -/
theorem cell9_arrivals :
    iter 145 1962143506 = 1 ∧ iter 150 17659291553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1962143506 ↔ P 17659291553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1962143506 ≠ iter k 17659291553 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3326: u = 163 + 3326*2048 = 6811811, B = 3923603218, arrivals 162/162. -/
theorem cell10_arrivals :
    iter 162 3923603218 = 1 ∧ iter 162 35312428961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3923603218 ↔ P 35312428961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 107, value 12656. -/
theorem cell10_meet : iter 107 3923603218 = iter 107 35312428961 := by
  decide +kernel
/-- Cell 11 at j = 3326: u = 1187 + 3326*4096 = 13624483, B = 7847702290, arrivals 171/152. -/
theorem cell11_arrivals :
    iter 171 7847702290 = 1 ∧ iter 152 70629320609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7847702290 ↔ P 70629320609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7847702290 ≠ iter k 70629320609 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3326: u = 7331 + 3326*8192 = 27253923, B = 15698259730, arrivals 172/172. -/
theorem cell12_arrivals :
    iter 172 15698259730 = 1 ∧ iter 172 141284337569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15698259730 ↔ P 141284337569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 96, value 587. -/
theorem cell12_meet : iter 96 15698259730 = iter 96 141284337569 := by
  decide +kernel
/-- Cell 13 at j = 3326: u = 3235 + 3326*16384 = 54496419, B = 31389937426, arrivals 127/219. -/
theorem cell13_arrivals :
    iter 127 31389937426 = 1 ∧ iter 219 282509436833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31389937426 ↔ P 282509436833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 31389937426 = iter 218 282509436833 := by
  decide +kernel
/-- Cell 14 at j = 3326: u = 11427 + 3326*32768 = 108997795, B = 62782730002, arrivals 220/136. -/
theorem cell14_arrivals :
    iter 220 62782730002 = 1 ∧ iter 136 565044570017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62782730002 ↔ P 565044570017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 219, value 2. -/
theorem cell14_meet : iter 219 62782730002 = iter 219 565044570017 := by
  decide +kernel
/-- Cell 16 at j = 3326: u = 27811 + 3326*131072 = 435973283, B = 251120611090, arrivals 152/233. -/
theorem cell16_arrivals :
    iter 152 251120611090 = 1 ∧ iter 233 2260085499809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251120611090 ↔ P 2260085499809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 251120611090 ≠ iter k 2260085499809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3326: u = 224419 + 3326*262144 = 872115363, B = 502338449170, arrivals 93/185. -/
theorem cell17_arrivals :
    iter 93 502338449170 = 1 ∧ iter 185 4521046042529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502338449170 ↔ P 4521046042529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 502338449170 = iter 184 4521046042529 := by
  decide +kernel
/-- Cell 18 at j = 3326: u = 93347 + 3326*524288 = 1743875235, B = 1004472135442, arrivals 178/224. -/
theorem cell18_arrivals :
    iter 178 1004472135442 = 1 ∧ iter 224 9040249218977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004472135442 ↔ P 9040249218977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1004472135442 = iter 223 9040249218977 := by
  decide +kernel
/-- Cell 28 at j = 3326: u = 409824419 + 3326*452984832 = 1507037375651, B = 868053528375058, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 868053528375058 = 1 ∧ iter 202 7812481755375521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868053528375058 ↔ P 7812481755375521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 574792049. -/
theorem cell28_meet : iter 76 868053528375058 = iter 76 7812481755375521 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3326: [0, 3, 7, 9, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3831634 ≠ iter k 34484705 ∧
    iter k 30658834 ≠ iter k 275929505 ∧
    iter k 490458898 ≠ iter k 4414130081 ∧
    iter k 1962143506 ≠ iter k 17659291553 ∧
    iter k 7847702290 ≠ iter k 70629320609 ∧
    iter k 251120611090 ≠ iter k 2260085499809 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3326

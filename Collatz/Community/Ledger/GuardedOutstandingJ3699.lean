set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3699.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3699, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3699 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3699.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3699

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










/-- Cell 0 at j = 3699: u = 0 + 3699*2 = 7398, B = 4261330, arrivals 149/68. -/
theorem cell0_arrivals :
    iter 149 4261330 = 1 ∧ iter 68 38351969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4261330 ↔ P 38351969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4261330 ≠ iter k 38351969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3699: u = 1 + 3699*4 = 14797, B = 8523154, arrivals 69/93. -/
theorem cell1_arrivals :
    iter 69 8523154 = 1 ∧ iter 93 76708385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8523154 ↔ P 76708385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 92, value 2. -/
theorem cell1_meet : iter 92 8523154 = iter 92 76708385 := by
  decide +kernel
/-- Cell 2 at j = 3699: u = 7 + 3699*8 = 29599, B = 17049106, arrivals 113/70. -/
theorem cell2_arrivals :
    iter 113 17049106 = 1 ∧ iter 70 153441953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17049106 ↔ P 153441953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17049106 ≠ iter k 153441953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3699: u = 11 + 3699*16 = 59195, B = 34096402, arrivals 106/103. -/
theorem cell3_arrivals :
    iter 106 34096402 = 1 ∧ iter 103 306867617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34096402 ↔ P 306867617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34096402 ≠ iter k 306867617 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3699: u = 19 + 3699*32 = 118387, B = 68190994, arrivals 156/153. -/
theorem cell4_arrivals :
    iter 156 68190994 = 1 ∧ iter 153 613718945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68190994 ↔ P 613718945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68190994 ≠ iter k 613718945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3699: u = 3 + 3699*64 = 236739, B = 136361746, arrivals 105/181. -/
theorem cell5_arrivals :
    iter 105 136361746 = 1 ∧ iter 181 1227255713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136361746 ↔ P 1227255713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 136361746 = iter 180 1227255713 := by
  decide +kernel
/-- Cell 6 at j = 3699: u = 99 + 3699*128 = 473571, B = 272776978, arrivals 74/90. -/
theorem cell6_arrivals :
    iter 74 272776978 = 1 ∧ iter 90 2454992801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272776978 ↔ P 2454992801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 89, value 2. -/
theorem cell6_meet : iter 89 272776978 = iter 89 2454992801 := by
  decide +kernel
/-- Cell 7 at j = 3699: u = 35 + 3699*256 = 946979, B = 545459986, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 545459986 = 1 ∧ iter 107 4909139873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545459986 ↔ P 4909139873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 184300616. -/
theorem cell7_meet : iter 19 545459986 = iter 19 4909139873 := by
  decide +kernel
/-- Cell 8 at j = 3699: u = 419 + 3699*512 = 1894307, B = 1091120914, arrivals 92/160. -/
theorem cell8_arrivals :
    iter 92 1091120914 = 1 ∧ iter 160 9820088225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091120914 ↔ P 9820088225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 1091120914 = iter 159 9820088225 := by
  decide +kernel
/-- Cell 9 at j = 3699: u = 675 + 3699*1024 = 3788451, B = 2182147858, arrivals 139/250. -/
theorem cell9_arrivals :
    iter 139 2182147858 = 1 ∧ iter 250 19639330721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2182147858 ↔ P 19639330721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2182147858 ≠ iter k 19639330721 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3699: u = 163 + 3699*2048 = 7575715, B = 4363611922, arrivals 167/159. -/
theorem cell10_arrivals :
    iter 167 4363611922 = 1 ∧ iter 159 39272507297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4363611922 ↔ P 39272507297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4363611922 = iter 166 39272507297 := by
  decide +kernel
/-- Cell 11 at j = 3699: u = 1187 + 3699*4096 = 15152291, B = 8727719698, arrivals 168/187. -/
theorem cell11_arrivals :
    iter 168 8727719698 = 1 ∧ iter 187 78549477281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8727719698 ↔ P 78549477281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8727719698 ≠ iter k 78549477281 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3699: u = 7331 + 3699*8192 = 30309539, B = 17458294546, arrivals 80/253. -/
theorem cell12_arrivals :
    iter 80 17458294546 = 1 ∧ iter 253 157124650913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17458294546 ↔ P 157124650913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17458294546 ≠ iter k 157124650913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3699: u = 3235 + 3699*16384 = 60607651, B = 34910007058, arrivals 254/216. -/
theorem cell13_arrivals :
    iter 254 34910007058 = 1 ∧ iter 216 314190063521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34910007058 ↔ P 314190063521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 253, value 2. -/
theorem cell13_meet : iter 253 34910007058 = iter 253 314190063521 := by
  decide +kernel
/-- Cell 14 at j = 3699: u = 11427 + 3699*32768 = 121220259, B = 69822869266, arrivals 209/255. -/
theorem cell14_arrivals :
    iter 209 69822869266 = 1 ∧ iter 255 628405823393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69822869266 ↔ P 628405823393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 254, value 2. -/
theorem cell14_meet : iter 254 69822869266 = iter 254 628405823393 := by
  decide +kernel
/-- Cell 16 at j = 3699: u = 27811 + 3699*131072 = 484863139, B = 279281168146, arrivals 257/257. -/
theorem cell16_arrivals :
    iter 257 279281168146 = 1 ∧ iter 257 2513530513313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279281168146 ↔ P 2513530513313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 1866081503. -/
theorem cell16_meet : iter 31 279281168146 = iter 31 2513530513313 := by
  decide +kernel
/-- Cell 17 at j = 3699: u = 224419 + 3699*262144 = 969895075, B = 558659563282, arrivals 117/185. -/
theorem cell17_arrivals :
    iter 117 558659563282 = 1 ∧ iter 185 5027936069537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558659563282 ↔ P 5027936069537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 558659563282 = iter 184 5027936069537 := by
  decide +kernel
/-- Cell 18 at j = 3699: u = 93347 + 3699*524288 = 1939434659, B = 1117114363666, arrivals 259/213. -/
theorem cell18_arrivals :
    iter 259 1117114363666 = 1 ∧ iter 213 10054029272993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1117114363666 ↔ P 10054029272993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 1117114363666 = iter 258 10054029272993 := by
  decide +kernel
/-- Cell 28 at j = 3699: u = 409824419 + 3699*452984832 = 1676000717987, B = 965376413560594, arrivals 386/386. -/
theorem cell28_arrivals :
    iter 386 965376413560594 = 1 ∧ iter 386 8688387722045345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965376413560594 ↔ P 8688387722045345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 90, value 2303846489. -/
theorem cell28_meet : iter 90 965376413560594 = iter 90 8688387722045345 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3699: [0, 2, 3, 4, 9, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4261330 ≠ iter k 38351969 ∧
    iter k 17049106 ≠ iter k 153441953 ∧
    iter k 34096402 ≠ iter k 306867617 ∧
    iter k 68190994 ≠ iter k 613718945 ∧
    iter k 2182147858 ≠ iter k 19639330721 ∧
    iter k 8727719698 ≠ iter k 78549477281 ∧
    iter k 17458294546 ≠ iter k 157124650913 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3699

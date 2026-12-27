set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2856.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2856, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2856 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2856.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2856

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










/-- Cell 0 at j = 2856: u = 0 + 2856*2 = 5712, B = 3290194, arrivals 136/98. -/
theorem cell0_arrivals :
    iter 136 3290194 = 1 ∧ iter 98 29611745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3290194 ↔ P 29611745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3290194 = iter 135 29611745 := by
  decide +kernel
/-- Cell 1 at j = 2856: u = 1 + 2856*4 = 11425, B = 6580882, arrivals 64/80. -/
theorem cell1_arrivals :
    iter 64 6580882 = 1 ∧ iter 80 59227937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6580882 ↔ P 59227937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 79, value 2. -/
theorem cell1_meet : iter 79 6580882 = iter 79 59227937 := by
  decide +kernel
/-- Cell 2 at j = 2856: u = 7 + 2856*8 = 22855, B = 13164562, arrivals 100/100. -/
theorem cell2_arrivals :
    iter 100 13164562 = 1 ∧ iter 100 118481057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13164562 ↔ P 118481057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 76, value 236. -/
theorem cell2_meet : iter 76 13164562 = iter 76 118481057 := by
  decide +kernel
/-- Cell 3 at j = 2856: u = 11 + 2856*16 = 45707, B = 26327314, arrivals 101/82. -/
theorem cell3_arrivals :
    iter 101 26327314 = 1 ∧ iter 82 236945825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26327314 ↔ P 236945825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26327314 ≠ iter k 236945825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2856: u = 19 + 2856*32 = 91411, B = 52652818, arrivals 132/116. -/
theorem cell4_arrivals :
    iter 132 52652818 = 1 ∧ iter 116 473875361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52652818 ↔ P 473875361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 52652818 = iter 131 473875361 := by
  decide +kernel
/-- Cell 5 at j = 2856: u = 3 + 2856*64 = 182787, B = 105285394, arrivals 103/206. -/
theorem cell5_arrivals :
    iter 103 105285394 = 1 ∧ iter 206 947568545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105285394 ↔ P 947568545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 105285394 ≠ iter k 947568545 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2856: u = 99 + 2856*128 = 365667, B = 210624274, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 210624274 = 1 ∧ iter 104 1895618465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210624274 ↔ P 1895618465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 3562319. -/
theorem cell6_meet : iter 36 210624274 = iter 36 1895618465 := by
  decide +kernel
/-- Cell 7 at j = 2856: u = 35 + 2856*256 = 731171, B = 421154578, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 421154578 = 1 ∧ iter 162 3790391201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421154578 ↔ P 3790391201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42163013. -/
theorem cell7_meet : iter 16 421154578 = iter 16 3790391201 := by
  decide +kernel
/-- Cell 8 at j = 2856: u = 419 + 2856*512 = 1462691, B = 842510098, arrivals 228/228. -/
theorem cell8_arrivals :
    iter 228 842510098 = 1 ∧ iter 228 7582590881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842510098 ↔ P 7582590881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 63259607. -/
theorem cell8_meet : iter 18 842510098 = iter 18 7582590881 := by
  decide +kernel
/-- Cell 9 at j = 2856: u = 675 + 2856*1024 = 2925219, B = 1684926226, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 1684926226 = 1 ∧ iter 107 15164336033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1684926226 ↔ P 15164336033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 80058476. -/
theorem cell9_meet : iter 25 1684926226 = iter 25 15164336033 := by
  decide +kernel
/-- Cell 10 at j = 2856: u = 163 + 2856*2048 = 5849251, B = 3369168658, arrivals 138/154. -/
theorem cell10_arrivals :
    iter 138 3369168658 = 1 ∧ iter 154 30322517921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3369168658 ↔ P 30322517921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 3369168658 = iter 153 30322517921 := by
  decide +kernel
/-- Cell 11 at j = 2856: u = 1187 + 2856*4096 = 11699363, B = 6738833170, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 6738833170 = 1 ∧ iter 139 60649498529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6738833170 ↔ P 60649498529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 26682707. -/
theorem cell11_meet : iter 27 6738833170 = iter 27 60649498529 := by
  decide +kernel
/-- Cell 12 at j = 2856: u = 7331 + 2856*8192 = 23403683, B = 13480521490, arrivals 124/278. -/
theorem cell12_arrivals :
    iter 124 13480521490 = 1 ∧ iter 278 121324693409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13480521490 ↔ P 121324693409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 277, value 2. -/
theorem cell12_meet : iter 277 13480521490 = iter 277 121324693409 := by
  decide +kernel
/-- Cell 13 at j = 2856: u = 3235 + 2856*16384 = 46795939, B = 26954460946, arrivals 157/125. -/
theorem cell13_arrivals :
    iter 157 26954460946 = 1 ∧ iter 125 242590148513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26954460946 ↔ P 242590148513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 2. -/
theorem cell13_meet : iter 156 26954460946 = iter 156 242590148513 := by
  decide +kernel
/-- Cell 14 at j = 2856: u = 11427 + 2856*32768 = 93596835, B = 53911777042, arrivals 93/177. -/
theorem cell14_arrivals :
    iter 93 53911777042 = 1 ∧ iter 177 485205993377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53911777042 ↔ P 485205993377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 53911777042 = iter 176 485205993377 := by
  decide +kernel
/-- Cell 16 at j = 2856: u = 27811 + 2856*131072 = 374369443, B = 215636799250, arrivals 198/198. -/
theorem cell16_arrivals :
    iter 198 215636799250 = 1 ∧ iter 198 1940731193249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215636799250 ↔ P 1940731193249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 151, value 33500. -/
theorem cell16_meet : iter 151 215636799250 = iter 151 1940731193249 := by
  decide +kernel
/-- Cell 17 at j = 2856: u = 224419 + 2856*262144 = 748907683, B = 431370825490, arrivals 161/321. -/
theorem cell17_arrivals :
    iter 161 431370825490 = 1 ∧ iter 321 3882337429409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431370825490 ↔ P 3882337429409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 320, value 2. -/
theorem cell17_meet : iter 320 431370825490 = iter 320 3882337429409 := by
  decide +kernel
/-- Cell 18 at j = 2856: u = 93347 + 2856*524288 = 1497459875, B = 862536888082, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 862536888082 = 1 ∧ iter 173 7762831992737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862536888082 ↔ P 7762831992737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 79, value 23798. -/
theorem cell18_meet : iter 79 862536888082 = iter 79 7762831992737 := by
  decide +kernel
/-- Cell 28 at j = 2856: u = 409824419 + 2856*452984832 = 1294134504611, B = 745421474656018, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 745421474656018 = 1 ∧ iter 243 6708793271904161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745421474656018 ↔ P 6708793271904161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 350205848885. -/
theorem cell28_meet : iter 38 745421474656018 = iter 38 6708793271904161 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2856: [3, 5]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26327314 ≠ iter k 236945825 ∧
    iter k 105285394 ≠ iter k 947568545 :=
  ⟨cell3_never_meet k, cell5_never_meet k⟩

end GuardedOutstandingJ2856

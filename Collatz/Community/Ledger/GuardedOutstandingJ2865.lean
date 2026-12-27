set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2865.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2865, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2865 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2865.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2865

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










/-- Cell 0 at j = 2865: u = 0 + 2865*2 = 5730, B = 3300562, arrivals 98/136. -/
theorem cell0_arrivals :
    iter 98 3300562 = 1 ∧ iter 136 29705057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3300562 ↔ P 29705057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3300562 = iter 135 29705057 := by
  decide +kernel
/-- Cell 1 at j = 2865: u = 1 + 2865*4 = 11461, B = 6601618, arrivals 99/80. -/
theorem cell1_arrivals :
    iter 99 6601618 = 1 ∧ iter 80 59414561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6601618 ↔ P 59414561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6601618 ≠ iter k 59414561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2865: u = 7 + 2865*8 = 22927, B = 13206034, arrivals 203/100. -/
theorem cell2_arrivals :
    iter 203 13206034 = 1 ∧ iter 100 118854305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13206034 ↔ P 118854305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13206034 ≠ iter k 118854305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2865: u = 11 + 2865*16 = 45851, B = 26410258, arrivals 85/158. -/
theorem cell3_arrivals :
    iter 85 26410258 = 1 ∧ iter 158 237692321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26410258 ↔ P 237692321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26410258 ≠ iter k 237692321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2865: u = 19 + 2865*32 = 91699, B = 52818706, arrivals 102/86. -/
theorem cell4_arrivals :
    iter 102 52818706 = 1 ∧ iter 86 475368353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52818706 ↔ P 475368353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 101, value 2. -/
theorem cell4_meet : iter 101 52818706 = iter 101 475368353 := by
  decide +kernel
/-- Cell 5 at j = 2865: u = 3 + 2865*64 = 183363, B = 105617170, arrivals 160/160. -/
theorem cell5_arrivals :
    iter 160 105617170 = 1 ∧ iter 160 950554529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105617170 ↔ P 950554529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 22582577. -/
theorem cell5_meet : iter 26 105617170 = iter 26 950554529 := by
  decide +kernel
/-- Cell 6 at j = 2865: u = 99 + 2865*128 = 366819, B = 211287826, arrivals 104/134. -/
theorem cell6_arrivals :
    iter 104 211287826 = 1 ∧ iter 134 1901590433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211287826 ↔ P 1901590433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 211287826 = iter 133 1901590433 := by
  decide +kernel
/-- Cell 7 at j = 2865: u = 35 + 2865*256 = 733475, B = 422481682, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 422481682 = 1 ∧ iter 105 3802335137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422481682 ↔ P 3802335137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 63443810. -/
theorem cell7_meet : iter 17 422481682 = iter 17 3802335137 := by
  decide +kernel
/-- Cell 8 at j = 2865: u = 419 + 2865*512 = 1467299, B = 845164306, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 845164306 = 1 ∧ iter 117 7606478753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845164306 ↔ P 7606478753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 71391260. -/
theorem cell8_meet : iter 21 845164306 = iter 21 7606478753 := by
  decide +kernel
/-- Cell 9 at j = 2865: u = 675 + 2865*1024 = 2934435, B = 1690234642, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 1690234642 = 1 ∧ iter 91 15212111777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1690234642 ↔ P 15212111777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 71387291. -/
theorem cell9_meet : iter 22 1690234642 = iter 22 15212111777 := by
  decide +kernel
/-- Cell 10 at j = 2865: u = 163 + 2865*2048 = 5867683, B = 3379785490, arrivals 211/165. -/
theorem cell10_arrivals :
    iter 211 3379785490 = 1 ∧ iter 165 30418069409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3379785490 ↔ P 30418069409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 210, value 2. -/
theorem cell10_meet : iter 210 3379785490 = iter 210 30418069409 := by
  decide +kernel
/-- Cell 11 at j = 2865: u = 1187 + 2865*4096 = 11736227, B = 6760066834, arrivals 139/166. -/
theorem cell11_arrivals :
    iter 139 6760066834 = 1 ∧ iter 166 60840601505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6760066834 ↔ P 60840601505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6760066834 ≠ iter k 60840601505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2865: u = 7331 + 2865*8192 = 23477411, B = 13522988818, arrivals 213/140. -/
theorem cell12_arrivals :
    iter 213 13522988818 = 1 ∧ iter 140 121706899361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13522988818 ↔ P 121706899361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13522988818 ≠ iter k 121706899361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2865: u = 3235 + 2865*16384 = 46943395, B = 27039395602, arrivals 168/138. -/
theorem cell13_arrivals :
    iter 168 27039395602 = 1 ∧ iter 138 243354560417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27039395602 ↔ P 243354560417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 27039395602 = iter 167 243354560417 := by
  decide +kernel
/-- Cell 14 at j = 2865: u = 11427 + 2865*32768 = 93891747, B = 54081646354, arrivals 142/93. -/
theorem cell14_arrivals :
    iter 142 54081646354 = 1 ∧ iter 93 486734817185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54081646354 ↔ P 486734817185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54081646354 ≠ iter k 486734817185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2865: u = 27811 + 2865*131072 = 375549091, B = 216316276498, arrivals 160/209. -/
theorem cell16_arrivals :
    iter 160 216316276498 = 1 ∧ iter 209 1946846488481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216316276498 ↔ P 1946846488481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 216316276498 ≠ iter k 1946846488481 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2865: u = 224419 + 2865*262144 = 751266979, B = 432729779986, arrivals 218/256. -/
theorem cell17_arrivals :
    iter 218 432729779986 = 1 ∧ iter 256 3894568019873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432729779986 ↔ P 3894568019873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 255, value 2. -/
theorem cell17_meet : iter 255 432729779986 = iter 255 3894568019873 := by
  decide +kernel
/-- Cell 18 at j = 2865: u = 93347 + 2865*524288 = 1502178467, B = 865254797074, arrivals 146/211. -/
theorem cell18_arrivals :
    iter 146 865254797074 = 1 ∧ iter 211 7787293173665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865254797074 ↔ P 7787293173665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 865254797074 ≠ iter k 7787293173665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2865: u = 409824419 + 2865*452984832 = 1298211368099, B = 747769748025106, arrivals 224/208. -/
theorem cell28_arrivals :
    iter 224 747769748025106 = 1 ∧ iter 208 6729927732225953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747769748025106 ↔ P 6729927732225953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 747769748025106 = iter 223 6729927732225953 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2865: [1, 2, 3, 11, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6601618 ≠ iter k 59414561 ∧
    iter k 13206034 ≠ iter k 118854305 ∧
    iter k 26410258 ≠ iter k 237692321 ∧
    iter k 6760066834 ≠ iter k 60840601505 ∧
    iter k 13522988818 ≠ iter k 121706899361 ∧
    iter k 54081646354 ≠ iter k 486734817185 ∧
    iter k 216316276498 ≠ iter k 1946846488481 ∧
    iter k 865254797074 ≠ iter k 7787293173665 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2865

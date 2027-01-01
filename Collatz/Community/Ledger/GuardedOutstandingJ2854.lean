set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2854.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2854, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2854 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2854.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2854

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










/-- Cell 0 at j = 2854: u = 0 + 2854*2 = 5708, B = 3287890, arrivals 79/201. -/
theorem cell0_arrivals :
    iter 79 3287890 = 1 ∧ iter 201 29591009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3287890 ↔ P 29591009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 200, value 2. -/
theorem cell0_meet : iter 200 3287890 = iter 200 29591009 := by
  decide +kernel
/-- Cell 1 at j = 2854: u = 1 + 2854*4 = 11417, B = 6576274, arrivals 137/137. -/
theorem cell1_arrivals :
    iter 137 6576274 = 1 ∧ iter 137 59186465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6576274 ↔ P 59186465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 234353. -/
theorem cell1_meet : iter 27 6576274 = iter 27 59186465 := by
  decide +kernel
/-- Cell 2 at j = 2854: u = 7 + 2854*8 = 22839, B = 13155346, arrivals 100/241. -/
theorem cell2_arrivals :
    iter 100 13155346 = 1 ∧ iter 241 118398113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13155346 ↔ P 118398113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13155346 ≠ iter k 118398113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2854: u = 11 + 2854*16 = 45675, B = 26308882, arrivals 101/204. -/
theorem cell3_arrivals :
    iter 101 26308882 = 1 ∧ iter 204 236779937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26308882 ↔ P 236779937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26308882 ≠ iter k 236779937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2854: u = 19 + 2854*32 = 91347, B = 52615954, arrivals 140/132. -/
theorem cell4_arrivals :
    iter 140 52615954 = 1 ∧ iter 132 473543585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52615954 ↔ P 473543585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 52615954 = iter 139 473543585 := by
  decide +kernel
/-- Cell 5 at j = 2854: u = 3 + 2854*64 = 182659, B = 105211666, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 105211666 = 1 ∧ iter 149 946904993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105211666 ↔ P 946904993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 8887259. -/
theorem cell5_meet : iter 21 105211666 = iter 21 946904993 := by
  decide +kernel
/-- Cell 6 at j = 2854: u = 99 + 2854*128 = 365411, B = 210476818, arrivals 142/150. -/
theorem cell6_arrivals :
    iter 142 210476818 = 1 ∧ iter 150 1894291361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210476818 ↔ P 1894291361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 210476818 = iter 149 1894291361 := by
  decide +kernel
/-- Cell 7 at j = 2854: u = 35 + 2854*256 = 730659, B = 420859666, arrivals 208/67. -/
theorem cell7_arrivals :
    iter 208 420859666 = 1 ∧ iter 67 3787736993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420859666 ↔ P 3787736993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 420859666 ≠ iter k 3787736993 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2854: u = 419 + 2854*512 = 1461667, B = 841920274, arrivals 209/209. -/
theorem cell8_arrivals :
    iter 209 841920274 = 1 ∧ iter 209 7577282465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841920274 ↔ P 7577282465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 131, value 776. -/
theorem cell8_meet : iter 131 841920274 = iter 131 7577282465 := by
  decide +kernel
/-- Cell 9 at j = 2854: u = 675 + 2854*1024 = 2923171, B = 1683746578, arrivals 107/229. -/
theorem cell9_arrivals :
    iter 107 1683746578 = 1 ∧ iter 229 15153719201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1683746578 ↔ P 15153719201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 228, value 2. -/
theorem cell9_meet : iter 228 1683746578 = iter 228 15153719201 := by
  decide +kernel
/-- Cell 10 at j = 2854: u = 163 + 2854*2048 = 5845155, B = 3366809362, arrivals 108/108. -/
theorem cell10_arrivals :
    iter 108 3366809362 = 1 ∧ iter 108 30301284257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3366809362 ↔ P 30301284257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 40, value 1186319. -/
theorem cell10_meet : iter 40 3366809362 = iter 40 30301284257 := by
  decide +kernel
/-- Cell 11 at j = 2854: u = 1187 + 2854*4096 = 11691171, B = 6734114578, arrivals 212/212. -/
theorem cell11_arrivals :
    iter 212 6734114578 = 1 ∧ iter 212 60607031201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6734114578 ↔ P 60607031201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 65162. -/
theorem cell11_meet : iter 107 6734114578 = iter 107 60607031201 := by
  decide +kernel
/-- Cell 12 at j = 2854: u = 7331 + 2854*8192 = 23387299, B = 13471084306, arrivals 148/251. -/
theorem cell12_arrivals :
    iter 148 13471084306 = 1 ∧ iter 251 121239758753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13471084306 ↔ P 121239758753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13471084306 ≠ iter k 121239758753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2854: u = 3235 + 2854*16384 = 46763171, B = 26935586578, arrivals 214/157. -/
theorem cell13_arrivals :
    iter 214 26935586578 = 1 ∧ iter 157 242420279201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26935586578 ↔ P 242420279201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26935586578 ≠ iter k 242420279201 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2854: u = 11427 + 2854*32768 = 93531299, B = 53874028306, arrivals 126/158. -/
theorem cell14_arrivals :
    iter 126 53874028306 = 1 ∧ iter 158 484866254753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53874028306 ↔ P 484866254753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 53874028306 = iter 157 484866254753 := by
  decide +kernel
/-- Cell 16 at j = 2854: u = 27811 + 2854*131072 = 374107299, B = 215485804306, arrivals 217/117. -/
theorem cell16_arrivals :
    iter 217 215485804306 = 1 ∧ iter 117 1939372238753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215485804306 ↔ P 1939372238753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 216, value 2. -/
theorem cell16_meet : iter 216 215485804306 = iter 216 1939372238753 := by
  decide +kernel
/-- Cell 17 at j = 2854: u = 224419 + 2854*262144 = 748383395, B = 431068835602, arrivals 153/245. -/
theorem cell17_arrivals :
    iter 153 431068835602 = 1 ∧ iter 245 3879619520417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431068835602 ↔ P 3879619520417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 244, value 2. -/
theorem cell17_meet : iter 244 431068835602 = iter 244 3879619520417 := by
  decide +kernel
/-- Cell 18 at j = 2854: u = 93347 + 2854*524288 = 1496411299, B = 861932908306, arrivals 146/219. -/
theorem cell18_arrivals :
    iter 146 861932908306 = 1 ∧ iter 219 7757396174753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861932908306 ↔ P 7757396174753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 861932908306 ≠ iter k 7757396174753 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2854: u = 409824419 + 2854*452984832 = 1293228534947, B = 744899636129554, arrivals 251/235. -/
theorem cell28_arrivals :
    iter 251 744899636129554 = 1 ∧ iter 235 6704096725165985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744899636129554 ↔ P 6704096725165985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 744899636129554 = iter 250 6704096725165985 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2854: [2, 3, 7, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13155346 ≠ iter k 118398113 ∧
    iter k 26308882 ≠ iter k 236779937 ∧
    iter k 420859666 ≠ iter k 3787736993 ∧
    iter k 13471084306 ≠ iter k 121239758753 ∧
    iter k 26935586578 ≠ iter k 242420279201 ∧
    iter k 861932908306 ≠ iter k 7757396174753 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2854

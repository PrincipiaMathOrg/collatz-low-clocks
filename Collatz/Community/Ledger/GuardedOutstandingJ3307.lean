set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3307.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3307, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3307 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3307.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3307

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










/-- Cell 0 at j = 3307: u = 0 + 3307*2 = 6614, B = 3809746, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 3809746 = 1 ∧ iter 103 34287713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3809746 ↔ P 34287713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 79, value 692. -/
theorem cell0_meet : iter 79 3809746 = iter 79 34287713 := by
  decide +kernel
/-- Cell 1 at j = 3307: u = 1 + 3307*4 = 13229, B = 7619986, arrivals 180/180. -/
theorem cell1_arrivals :
    iter 180 7619986 = 1 ∧ iter 180 68579873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7619986 ↔ P 68579873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 489341. -/
theorem cell1_meet : iter 42 7619986 = iter 42 68579873 := by
  decide +kernel
/-- Cell 2 at j = 3307: u = 7 + 3307*8 = 26463, B = 15242770, arrivals 124/124. -/
theorem cell2_arrivals :
    iter 124 15242770 = 1 ∧ iter 124 137184929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15242770 ↔ P 137184929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 22, value 643781. -/
theorem cell2_meet : iter 22 15242770 = iter 22 137184929 := by
  decide +kernel
/-- Cell 3 at j = 3307: u = 11 + 3307*16 = 52923, B = 30483730, arrivals 98/98. -/
theorem cell3_arrivals :
    iter 98 30483730 = 1 ∧ iter 98 274353569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30483730 ↔ P 274353569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 96671. -/
theorem cell3_meet : iter 40 30483730 = iter 40 274353569 := by
  decide +kernel
/-- Cell 4 at j = 3307: u = 19 + 3307*32 = 105843, B = 60965650, arrivals 156/248. -/
theorem cell4_arrivals :
    iter 156 60965650 = 1 ∧ iter 248 548690849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60965650 ↔ P 548690849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 247, value 2. -/
theorem cell4_meet : iter 247 60965650 = iter 247 548690849 := by
  decide +kernel
/-- Cell 5 at j = 3307: u = 3 + 3307*64 = 211651, B = 121911058, arrivals 92/92. -/
theorem cell5_arrivals :
    iter 92 121911058 = 1 ∧ iter 92 1097199521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121911058 ↔ P 1097199521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 17377640. -/
theorem cell5_meet : iter 25 121911058 = iter 25 1097199521 := by
  decide +kernel
/-- Cell 6 at j = 3307: u = 99 + 3307*128 = 423395, B = 243875602, arrivals 166/158. -/
theorem cell6_arrivals :
    iter 166 243875602 = 1 ∧ iter 158 2194880417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243875602 ↔ P 2194880417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 243875602 = iter 165 2194880417 := by
  decide +kernel
/-- Cell 7 at j = 3307: u = 35 + 3307*256 = 846627, B = 487657234, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 487657234 = 1 ∧ iter 167 4388915105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487657234 ↔ P 4388915105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 247155239. -/
theorem cell7_meet : iter 20 487657234 = iter 20 4388915105 := by
  decide +kernel
/-- Cell 8 at j = 3307: u = 419 + 3307*512 = 1693603, B = 975515410, arrivals 187/160. -/
theorem cell8_arrivals :
    iter 187 975515410 = 1 ∧ iter 160 8779638689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975515410 ↔ P 8779638689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 975515410 ≠ iter k 8779638689 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3307: u = 675 + 3307*1024 = 3387043, B = 1950936850, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 1950936850 = 1 ∧ iter 112 17558431649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1950936850 ↔ P 17558431649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 60, value 1045208. -/
theorem cell9_meet : iter 60 1950936850 = iter 60 17558431649 := by
  decide +kernel
/-- Cell 10 at j = 3307: u = 163 + 3307*2048 = 6772899, B = 3901189906, arrivals 165/151. -/
theorem cell10_arrivals :
    iter 165 3901189906 = 1 ∧ iter 151 35110709153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3901189906 ↔ P 35110709153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3901189906 = iter 164 35110709153 := by
  decide +kernel
/-- Cell 11 at j = 3307: u = 1187 + 3307*4096 = 13546659, B = 7802875666, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 7802875666 = 1 ∧ iter 190 70225880993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7802875666 ↔ P 70225880993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 23488013. -/
theorem cell11_meet : iter 48 7802875666 = iter 48 70225880993 := by
  decide +kernel
/-- Cell 12 at j = 3307: u = 7331 + 3307*8192 = 27098275, B = 15608606482, arrivals 153/183. -/
theorem cell12_arrivals :
    iter 153 15608606482 = 1 ∧ iter 183 140477458337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15608606482 ↔ P 140477458337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 15608606482 = iter 182 140477458337 := by
  decide +kernel
/-- Cell 13 at j = 3307: u = 3235 + 3307*16384 = 54185123, B = 31210630930, arrivals 203/203. -/
theorem cell13_arrivals :
    iter 203 31210630930 = 1 ∧ iter 203 280895678369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31210630930 ↔ P 280895678369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 119, value 53750. -/
theorem cell13_meet : iter 119 31210630930 = iter 119 280895678369 := by
  decide +kernel
/-- Cell 14 at j = 3307: u = 11427 + 3307*32768 = 108375203, B = 62424117010, arrivals 155/342. -/
theorem cell14_arrivals :
    iter 155 62424117010 = 1 ∧ iter 342 561817053089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62424117010 ↔ P 561817053089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62424117010 ≠ iter k 561817053089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3307: u = 27811 + 3307*131072 = 433482915, B = 249686159122, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 249686159122 = 1 ∧ iter 157 2247175432097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249686159122 ↔ P 2247175432097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 7829156. -/
theorem cell16_meet : iter 53 249686159122 = iter 53 2247175432097 := by
  decide +kernel
/-- Cell 17 at j = 3307: u = 224419 + 3307*262144 = 867134627, B = 499469545234, arrivals 188/242. -/
theorem cell17_arrivals :
    iter 188 499469545234 = 1 ∧ iter 242 4495225907105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499469545234 ↔ P 4495225907105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 499469545234 = iter 241 4495225907105 := by
  decide +kernel
/-- Cell 18 at j = 3307: u = 93347 + 3307*524288 = 1733913763, B = 998734327570, arrivals 159/262. -/
theorem cell18_arrivals :
    iter 159 998734327570 = 1 ∧ iter 262 8988608948129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998734327570 ↔ P 8988608948129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 998734327570 ≠ iter k 8988608948129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3307: u = 409824419 + 3307*452984832 = 1498430663843, B = 863096062373650, arrivals 210/248. -/
theorem cell28_arrivals :
    iter 210 863096062373650 = 1 ∧ iter 248 7767864561362849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863096062373650 ↔ P 7767864561362849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 863096062373650 = iter 247 7767864561362849 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3307: [8, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 975515410 ≠ iter k 8779638689 ∧
    iter k 62424117010 ≠ iter k 561817053089 ∧
    iter k 998734327570 ≠ iter k 8988608948129 :=
  ⟨cell8_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3307

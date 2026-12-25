set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2620.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2620, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2620 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2620.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2620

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










/-- Cell 0 at j = 2620: u = 0 + 2620*2 = 5240, B = 3018322, arrivals 166/147. -/
theorem cell0_arrivals :
    iter 166 3018322 = 1 ∧ iter 147 27164897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3018322 ↔ P 27164897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3018322 ≠ iter k 27164897 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2620: u = 1 + 2620*4 = 10481, B = 6037138, arrivals 64/91. -/
theorem cell1_arrivals :
    iter 64 6037138 = 1 ∧ iter 91 54334241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6037138 ↔ P 54334241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6037138 ≠ iter k 54334241 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2620: u = 7 + 2620*8 = 20967, B = 12077074, arrivals 233/95. -/
theorem cell2_arrivals :
    iter 233 12077074 = 1 ∧ iter 95 108693665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12077074 ↔ P 108693665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 232, value 2. -/
theorem cell2_meet : iter 232 12077074 = iter 232 108693665 := by
  decide +kernel
/-- Cell 3 at j = 2620: u = 11 + 2620*16 = 41931, B = 24152338, arrivals 112/150. -/
theorem cell3_arrivals :
    iter 112 24152338 = 1 ∧ iter 150 217371041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24152338 ↔ P 217371041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 24152338 = iter 149 217371041 := by
  decide +kernel
/-- Cell 4 at j = 2620: u = 19 + 2620*32 = 83859, B = 48302866, arrivals 170/170. -/
theorem cell4_arrivals :
    iter 170 48302866 = 1 ∧ iter 170 434725793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48302866 ↔ P 434725793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 65, value 21836. -/
theorem cell4_meet : iter 65 48302866 = iter 65 434725793 := by
  decide +kernel
/-- Cell 5 at j = 2620: u = 3 + 2620*64 = 167683, B = 96585490, arrivals 255/190. -/
theorem cell5_arrivals :
    iter 255 96585490 = 1 ∧ iter 190 869269409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96585490 ↔ P 869269409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 96585490 ≠ iter k 869269409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2620: u = 99 + 2620*128 = 335459, B = 193224466, arrivals 180/172. -/
theorem cell6_arrivals :
    iter 180 193224466 = 1 ∧ iter 172 1739020193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193224466 ↔ P 1739020193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 193224466 = iter 179 1739020193 := by
  decide +kernel
/-- Cell 7 at j = 2620: u = 35 + 2620*256 = 670755, B = 386354962, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 386354962 = 1 ∧ iter 127 3477194657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386354962 ↔ P 3477194657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38679122. -/
theorem cell7_meet : iter 16 386354962 = iter 16 3477194657 := by
  decide +kernel
/-- Cell 8 at j = 2620: u = 419 + 2620*512 = 1341859, B = 772910866, arrivals 101/182. -/
theorem cell8_arrivals :
    iter 101 772910866 = 1 ∧ iter 182 6956197793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772910866 ↔ P 6956197793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 772910866 ≠ iter k 6956197793 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2620: u = 675 + 2620*1024 = 2683555, B = 1545727762, arrivals 118/156. -/
theorem cell9_arrivals :
    iter 118 1545727762 = 1 ∧ iter 156 13911549857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1545727762 ↔ P 13911549857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 1545727762 = iter 155 13911549857 := by
  decide +kernel
/-- Cell 10 at j = 2620: u = 163 + 2620*2048 = 5365923, B = 3090771730, arrivals 176/214. -/
theorem cell10_arrivals :
    iter 176 3090771730 = 1 ∧ iter 214 27816945569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3090771730 ↔ P 27816945569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 3090771730 = iter 213 27816945569 := by
  decide +kernel
/-- Cell 11 at j = 2620: u = 1187 + 2620*4096 = 10732707, B = 6182039314, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 6182039314 = 1 ∧ iter 158 55638353825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6182039314 ↔ P 55638353825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 48956114. -/
theorem cell11_meet : iter 26 6182039314 = iter 26 55638353825 := by
  decide +kernel
/-- Cell 12 at j = 2620: u = 7331 + 2620*8192 = 21470371, B = 12366933778, arrivals 105/243. -/
theorem cell12_arrivals :
    iter 105 12366933778 = 1 ∧ iter 243 111302404001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12366933778 ↔ P 111302404001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 242, value 2. -/
theorem cell12_meet : iter 242 12366933778 = iter 242 111302404001 := by
  decide +kernel
/-- Cell 13 at j = 2620: u = 3235 + 2620*16384 = 42929315, B = 24727285522, arrivals 171/160. -/
theorem cell13_arrivals :
    iter 171 24727285522 = 1 ∧ iter 160 222545569697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24727285522 ↔ P 222545569697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24727285522 ≠ iter k 222545569697 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2620: u = 11427 + 2620*32768 = 85863587, B = 49457426194, arrivals 218/161. -/
theorem cell14_arrivals :
    iter 218 49457426194 = 1 ∧ iter 161 445116835745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49457426194 ↔ P 445116835745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49457426194 ≠ iter k 445116835745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2620: u = 27811 + 2620*131072 = 343436451, B = 197819395858, arrivals 174/182. -/
theorem cell16_arrivals :
    iter 174 197819395858 = 1 ∧ iter 182 1780374562721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197819395858 ↔ P 1780374562721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 197819395858 = iter 181 1780374562721 := by
  decide +kernel
/-- Cell 17 at j = 2620: u = 224419 + 2620*262144 = 687041699, B = 395736018706, arrivals 110/164. -/
theorem cell17_arrivals :
    iter 110 395736018706 = 1 ∧ iter 164 3561624168353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395736018706 ↔ P 3561624168353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 395736018706 = iter 163 3561624168353 := by
  decide +kernel
/-- Cell 18 at j = 2620: u = 93347 + 2620*524288 = 1373727907, B = 791267274514, arrivals 165/165. -/
theorem cell18_arrivals :
    iter 165 791267274514 = 1 ∧ iter 165 7121405470625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791267274514 ↔ P 7121405470625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 55, value 167473973. -/
theorem cell18_meet : iter 55 791267274514 = iter 55 7121405470625 := by
  decide +kernel
/-- Cell 28 at j = 2620: u = 409824419 + 2620*452984832 = 1187230084259, B = 683844528533266, arrivals 333/227. -/
theorem cell28_arrivals :
    iter 333 683844528533266 = 1 ∧ iter 227 6154600756799393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683844528533266 ↔ P 6154600756799393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 332, value 2. -/
theorem cell28_meet : iter 332 683844528533266 = iter 332 6154600756799393 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2620: [0, 1, 5, 8, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3018322 ≠ iter k 27164897 ∧
    iter k 6037138 ≠ iter k 54334241 ∧
    iter k 96585490 ≠ iter k 869269409 ∧
    iter k 772910866 ≠ iter k 6956197793 ∧
    iter k 24727285522 ≠ iter k 222545569697 ∧
    iter k 49457426194 ≠ iter k 445116835745 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2620

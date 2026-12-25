set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1687.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1687, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1687 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1687.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1687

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










/-- Cell 0 at j = 1687: u = 0 + 1687*2 = 3374, B = 1943506, arrivals 140/67. -/
theorem cell0_arrivals :
    iter 140 1943506 = 1 ∧ iter 67 17491553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1943506 ↔ P 17491553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1943506 ≠ iter k 17491553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1687: u = 1 + 1687*4 = 6749, B = 3887506, arrivals 65/141. -/
theorem cell1_arrivals :
    iter 65 3887506 = 1 ∧ iter 141 34987553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3887506 ↔ P 34987553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 3887506 = iter 140 34987553 := by
  decide +kernel
/-- Cell 2 at j = 1687: u = 7 + 1687*8 = 13503, B = 7777810, arrivals 69/69. -/
theorem cell2_arrivals :
    iter 69 7777810 = 1 ∧ iter 69 70000289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7777810 ↔ P 70000289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 42, value 6167. -/
theorem cell2_meet : iter 42 7777810 = iter 42 70000289 := by
  decide +kernel
/-- Cell 3 at j = 1687: u = 11 + 1687*16 = 27003, B = 15553810, arrivals 151/119. -/
theorem cell3_arrivals :
    iter 151 15553810 = 1 ∧ iter 119 139984289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15553810 ↔ P 139984289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 150, value 2. -/
theorem cell3_meet : iter 150 15553810 = iter 150 139984289 := by
  decide +kernel
/-- Cell 4 at j = 1687: u = 19 + 1687*32 = 54003, B = 31105810, arrivals 163/144. -/
theorem cell4_arrivals :
    iter 163 31105810 = 1 ∧ iter 144 279952289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31105810 ↔ P 279952289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31105810 ≠ iter k 279952289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1687: u = 3 + 1687*64 = 107971, B = 62191378, arrivals 153/145. -/
theorem cell5_arrivals :
    iter 153 62191378 = 1 ∧ iter 145 559722401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62191378 ↔ P 559722401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 62191378 = iter 152 559722401 := by
  decide +kernel
/-- Cell 6 at j = 1687: u = 99 + 1687*128 = 216035, B = 124436242, arrivals 206/206. -/
theorem cell6_arrivals :
    iter 206 124436242 = 1 ∧ iter 206 1119926177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124436242 ↔ P 1119926177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 53, value 948143. -/
theorem cell6_meet : iter 53 124436242 = iter 53 1119926177 := by
  decide +kernel
/-- Cell 7 at j = 1687: u = 35 + 1687*256 = 431907, B = 248778514, arrivals 155/185. -/
theorem cell7_arrivals :
    iter 155 248778514 = 1 ∧ iter 185 2239006625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248778514 ↔ P 2239006625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 184, value 2. -/
theorem cell7_meet : iter 184 248778514 = iter 184 2239006625 := by
  decide +kernel
/-- Cell 8 at j = 1687: u = 419 + 1687*512 = 864163, B = 497757970, arrivals 102/102. -/
theorem cell8_arrivals :
    iter 102 497757970 = 1 ∧ iter 102 4479821729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497757970 ↔ P 4479821729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 7883579. -/
theorem cell8_meet : iter 25 497757970 = iter 25 4479821729 := by
  decide +kernel
/-- Cell 9 at j = 1687: u = 675 + 1687*1024 = 1728163, B = 995421970, arrivals 168/168. -/
theorem cell9_arrivals :
    iter 168 995421970 = 1 ∧ iter 168 8958797729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995421970 ↔ P 8958797729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 86, value 470. -/
theorem cell9_meet : iter 86 995421970 = iter 86 8958797729 := by
  decide +kernel
/-- Cell 10 at j = 1687: u = 163 + 1687*2048 = 3455139, B = 1990160146, arrivals 150/150. -/
theorem cell10_arrivals :
    iter 150 1990160146 = 1 ∧ iter 150 17911441313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1990160146 ↔ P 17911441313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 69, value 6248. -/
theorem cell10_meet : iter 69 1990160146 = iter 69 17911441313 := by
  decide +kernel
/-- Cell 11 at j = 1687: u = 1187 + 1687*4096 = 6911139, B = 3980816146, arrivals 159/127. -/
theorem cell11_arrivals :
    iter 159 3980816146 = 1 ∧ iter 127 35827345313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3980816146 ↔ P 35827345313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 158, value 2. -/
theorem cell11_meet : iter 158 3980816146 = iter 158 35827345313 := by
  decide +kernel
/-- Cell 12 at j = 1687: u = 7331 + 1687*8192 = 13827235, B = 7964487442, arrivals 106/190. -/
theorem cell12_arrivals :
    iter 106 7964487442 = 1 ∧ iter 190 71680386977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7964487442 ↔ P 71680386977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 7964487442 = iter 189 71680386977 := by
  decide +kernel
/-- Cell 13 at j = 1687: u = 3235 + 1687*16384 = 27643043, B = 15922392850, arrivals 129/129. -/
theorem cell13_arrivals :
    iter 129 15922392850 = 1 ∧ iter 129 143301535649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15922392850 ↔ P 143301535649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 5325464. -/
theorem cell13_meet : iter 48 15922392850 = iter 48 143301535649 := by
  decide +kernel
/-- Cell 14 at j = 1687: u = 11427 + 1687*32768 = 55291043, B = 31847640850, arrivals 214/192. -/
theorem cell14_arrivals :
    iter 214 31847640850 = 1 ∧ iter 192 286628767649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31847640850 ↔ P 286628767649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 213, value 2. -/
theorem cell14_meet : iter 213 31847640850 = iter 213 286628767649 := by
  decide +kernel
/-- Cell 16 at j = 1687: u = 27811 + 1687*131072 = 221146275, B = 127380254482, arrivals 305/175. -/
theorem cell16_arrivals :
    iter 305 127380254482 = 1 ∧ iter 175 1146422290337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127380254482 ↔ P 1146422290337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 304, value 2. -/
theorem cell16_meet : iter 304 127380254482 = iter 304 1146422290337 := by
  decide +kernel
/-- Cell 17 at j = 1687: u = 224419 + 1687*262144 = 442461347, B = 254857735954, arrivals 195/157. -/
theorem cell17_arrivals :
    iter 195 254857735954 = 1 ∧ iter 157 2293719623585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254857735954 ↔ P 2293719623585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 194, value 2. -/
theorem cell17_meet : iter 194 254857735954 = iter 194 2293719623585 := by
  decide +kernel
/-- Cell 18 at j = 1687: u = 93347 + 1687*524288 = 884567203, B = 509510709010, arrivals 120/334. -/
theorem cell18_arrivals :
    iter 120 509510709010 = 1 ∧ iter 334 4585596381089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509510709010 ↔ P 4585596381089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 333, value 2. -/
theorem cell18_meet : iter 333 509510709010 = iter 333 4585596381089 := by
  decide +kernel
/-- Cell 28 at j = 1687: u = 409824419 + 1687*452984832 = 764595236003, B = 440406855937810, arrivals 223/239. -/
theorem cell28_arrivals :
    iter 223 440406855937810 = 1 ∧ iter 239 3963661703440289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440406855937810 ↔ P 3963661703440289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 238, value 2. -/
theorem cell28_meet : iter 238 440406855937810 = iter 238 3963661703440289 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1687: [0, 4]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1943506 ≠ iter k 17491553 ∧
    iter k 31105810 ≠ iter k 279952289 :=
  ⟨cell0_never_meet k, cell4_never_meet k⟩

end GuardedOutstandingJ1687

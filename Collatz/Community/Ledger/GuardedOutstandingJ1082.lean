set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1082.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1082, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1082 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1082.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1082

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










/-- Cell 0 at j = 1082: u = 0 + 1082*2 = 2164, B = 1246546, arrivals 160/122. -/
theorem cell0_arrivals :
    iter 160 1246546 = 1 ∧ iter 122 11218913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1246546 ↔ P 11218913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 1246546 = iter 159 11218913 := by
  decide +kernel
/-- Cell 1 at j = 1082: u = 1 + 1082*4 = 4329, B = 2493586, arrivals 77/91. -/
theorem cell1_arrivals :
    iter 77 2493586 = 1 ∧ iter 91 22442273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2493586 ↔ P 22442273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 2. -/
theorem cell1_meet : iter 90 2493586 = iter 90 22442273 := by
  decide +kernel
/-- Cell 2 at j = 1082: u = 7 + 1082*8 = 8663, B = 4989970, arrivals 92/154. -/
theorem cell2_arrivals :
    iter 92 4989970 = 1 ∧ iter 154 44909729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4989970 ↔ P 44909729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 4989970 = iter 153 44909729 := by
  decide +kernel
/-- Cell 3 at j = 1082: u = 11 + 1082*16 = 17323, B = 9978130, arrivals 93/155. -/
theorem cell3_arrivals :
    iter 93 9978130 = 1 ∧ iter 155 89803169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9978130 ↔ P 89803169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 9978130 = iter 154 89803169 := by
  decide +kernel
/-- Cell 4 at j = 1082: u = 19 + 1082*32 = 34643, B = 19954450, arrivals 118/118. -/
theorem cell4_arrivals :
    iter 118 19954450 = 1 ∧ iter 118 179590049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19954450 ↔ P 179590049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 112, value 20. -/
theorem cell4_meet : iter 112 19954450 = iter 112 179590049 := by
  decide +kernel
/-- Cell 5 at j = 1082: u = 3 + 1082*64 = 69251, B = 39888658, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 39888658 = 1 ∧ iter 127 358997921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39888658 ↔ P 358997921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 81, value 5417. -/
theorem cell5_meet : iter 81 39888658 = iter 81 358997921 := by
  decide +kernel
/-- Cell 6 at j = 1082: u = 99 + 1082*128 = 138595, B = 79830802, arrivals 112/139. -/
theorem cell6_arrivals :
    iter 112 79830802 = 1 ∧ iter 139 718477217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79830802 ↔ P 718477217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 79830802 ≠ iter k 718477217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1082: u = 35 + 1082*256 = 277027, B = 159567634, arrivals 140/197. -/
theorem cell7_arrivals :
    iter 140 159567634 = 1 ∧ iter 197 1436108705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159567634 ↔ P 1436108705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 159567634 ≠ iter k 1436108705 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1082: u = 419 + 1082*512 = 554403, B = 319336210, arrivals 141/149. -/
theorem cell8_arrivals :
    iter 141 319336210 = 1 ∧ iter 149 2874025889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319336210 ↔ P 2874025889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 148, value 2. -/
theorem cell8_meet : iter 148 319336210 = iter 148 2874025889 := by
  decide +kernel
/-- Cell 9 at j = 1082: u = 675 + 1082*1024 = 1108643, B = 638578450, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 638578450 = 1 ∧ iter 161 5747206049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638578450 ↔ P 5747206049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 82, value 4817. -/
theorem cell9_meet : iter 82 638578450 = iter 82 5747206049 := by
  decide +kernel
/-- Cell 10 at j = 1082: u = 163 + 1082*2048 = 2216099, B = 1276473106, arrivals 105/170. -/
theorem cell10_arrivals :
    iter 105 1276473106 = 1 ∧ iter 170 11488257953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1276473106 ↔ P 11488257953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1276473106 ≠ iter k 11488257953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1082: u = 1187 + 1082*4096 = 4433059, B = 2553442066, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 2553442066 = 1 ∧ iter 174 22980978593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2553442066 ↔ P 22980978593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 45497099. -/
theorem cell11_meet : iter 28 2553442066 = iter 28 22980978593 := by
  decide +kernel
/-- Cell 12 at j = 1082: u = 7331 + 1082*8192 = 8871075, B = 5109739282, arrivals 172/145. -/
theorem cell12_arrivals :
    iter 172 5109739282 = 1 ∧ iter 145 45987653537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5109739282 ↔ P 45987653537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5109739282 ≠ iter k 45987653537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1082: u = 3235 + 1082*16384 = 17730723, B = 10212896530, arrivals 184/184. -/
theorem cell13_arrivals :
    iter 184 10212896530 = 1 ∧ iter 184 91916068769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10212896530 ↔ P 91916068769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 4103642. -/
theorem cell13_meet : iter 62 10212896530 = iter 62 91916068769 := by
  decide +kernel
/-- Cell 14 at j = 1082: u = 11427 + 1082*32768 = 35466403, B = 20428648210, arrivals 82/104. -/
theorem cell14_arrivals :
    iter 82 20428648210 = 1 ∧ iter 104 183857833889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20428648210 ↔ P 183857833889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 103, value 2. -/
theorem cell14_meet : iter 103 20428648210 = iter 103 183857833889 := by
  decide +kernel
/-- Cell 16 at j = 1082: u = 27811 + 1082*131072 = 141847715, B = 81704283922, arrivals 106/306. -/
theorem cell16_arrivals :
    iter 106 81704283922 = 1 ∧ iter 306 735338555297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81704283922 ↔ P 735338555297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 305, value 2. -/
theorem cell16_meet : iter 305 81704283922 = iter 305 735338555297 := by
  decide +kernel
/-- Cell 17 at j = 1082: u = 224419 + 1082*262144 = 283864227, B = 163505794834, arrivals 107/123. -/
theorem cell17_arrivals :
    iter 107 163505794834 = 1 ∧ iter 123 1471552153505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163505794834 ↔ P 1471552153505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 122, value 2. -/
theorem cell17_meet : iter 122 163505794834 = iter 122 1471552153505 := by
  decide +kernel
/-- Cell 18 at j = 1082: u = 93347 + 1082*524288 = 567372963, B = 326806826770, arrivals 113/208. -/
theorem cell18_arrivals :
    iter 113 326806826770 = 1 ∧ iter 208 2941261440929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326806826770 ↔ P 2941261440929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 326806826770 ≠ iter k 2941261440929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1082: u = 409824419 + 1082*452984832 = 490539412643, B = 282550701682450, arrivals 145/248. -/
theorem cell28_arrivals :
    iter 145 282550701682450 = 1 ∧ iter 248 2542956315142049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282550701682450 ↔ P 2542956315142049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 282550701682450 ≠ iter k 2542956315142049 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1082: [6, 7, 10, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 79830802 ≠ iter k 718477217 ∧
    iter k 159567634 ≠ iter k 1436108705 ∧
    iter k 1276473106 ≠ iter k 11488257953 ∧
    iter k 5109739282 ≠ iter k 45987653537 ∧
    iter k 326806826770 ≠ iter k 2941261440929 ∧
    iter k 282550701682450 ≠ iter k 2542956315142049 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1082

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3286.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3286, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3286 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3286.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3286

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










/-- Cell 0 at j = 3286: u = 0 + 3286*2 = 6572, B = 3785554, arrivals 152/152. -/
theorem cell0_arrivals :
    iter 152 3785554 = 1 ∧ iter 152 34069985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3785554 ↔ P 34069985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 30, value 455294. -/
theorem cell0_meet : iter 30 3785554 = iter 30 34069985 := by
  decide +kernel
/-- Cell 1 at j = 3286: u = 1 + 3286*4 = 13145, B = 7571602, arrivals 156/156. -/
theorem cell1_arrivals :
    iter 156 7571602 = 1 ∧ iter 156 68144417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7571602 ↔ P 68144417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 43711022. -/
theorem cell1_meet : iter 26 7571602 = iter 26 68144417 := by
  decide +kernel
/-- Cell 2 at j = 3286: u = 7 + 3286*8 = 26295, B = 15146002, arrivals 73/181. -/
theorem cell2_arrivals :
    iter 73 15146002 = 1 ∧ iter 181 136314017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15146002 ↔ P 136314017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 15146002 = iter 180 136314017 := by
  decide +kernel
/-- Cell 3 at j = 3286: u = 11 + 3286*16 = 52587, B = 30290194, arrivals 136/155. -/
theorem cell3_arrivals :
    iter 136 30290194 = 1 ∧ iter 155 272611745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30290194 ↔ P 272611745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30290194 ≠ iter k 272611745 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3286: u = 19 + 3286*32 = 105171, B = 60578578, arrivals 156/91. -/
theorem cell4_arrivals :
    iter 156 60578578 = 1 ∧ iter 91 545207201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60578578 ↔ P 545207201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60578578 ≠ iter k 545207201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3286: u = 3 + 3286*64 = 210307, B = 121136914, arrivals 92/111. -/
theorem cell5_arrivals :
    iter 92 121136914 = 1 ∧ iter 111 1090232225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121136914 ↔ P 1090232225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 121136914 ≠ iter k 1090232225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3286: u = 99 + 3286*128 = 420707, B = 242327314, arrivals 158/177. -/
theorem cell6_arrivals :
    iter 158 242327314 = 1 ∧ iter 177 2180945825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242327314 ↔ P 2180945825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 242327314 ≠ iter k 2180945825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3286: u = 35 + 3286*256 = 841251, B = 484560658, arrivals 162/102. -/
theorem cell7_arrivals :
    iter 162 484560658 = 1 ∧ iter 102 4361045921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484560658 ↔ P 4361045921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 161, value 2. -/
theorem cell7_meet : iter 161 484560658 = iter 161 4361045921 := by
  decide +kernel
/-- Cell 8 at j = 3286: u = 419 + 3286*512 = 1682851, B = 969322258, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 969322258 = 1 ∧ iter 95 8723900321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969322258 ↔ P 8723900321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 53, value 30395. -/
theorem cell8_meet : iter 53 969322258 = iter 53 8723900321 := by
  decide +kernel
/-- Cell 9 at j = 3286: u = 675 + 3286*1024 = 3365539, B = 1938550546, arrivals 207/207. -/
theorem cell9_arrivals :
    iter 207 1938550546 = 1 ∧ iter 207 17446954913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1938550546 ↔ P 17446954913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 51811490. -/
theorem cell9_meet : iter 29 1938550546 = iter 29 17446954913 := by
  decide +kernel
/-- Cell 10 at j = 3286: u = 163 + 3286*2048 = 6729891, B = 3876417298, arrivals 170/235. -/
theorem cell10_arrivals :
    iter 170 3876417298 = 1 ∧ iter 235 34887755681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3876417298 ↔ P 34887755681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3876417298 ≠ iter k 34887755681 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3286: u = 1187 + 3286*4096 = 13460643, B = 7753330450, arrivals 171/209. -/
theorem cell11_arrivals :
    iter 171 7753330450 = 1 ∧ iter 209 69779974049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7753330450 ↔ P 69779974049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 7753330450 = iter 208 69779974049 := by
  decide +kernel
/-- Cell 12 at j = 3286: u = 7331 + 3286*8192 = 26926243, B = 15509516050, arrivals 191/164. -/
theorem cell12_arrivals :
    iter 191 15509516050 = 1 ∧ iter 164 139585644449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15509516050 ↔ P 139585644449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15509516050 ≠ iter k 139585644449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3286: u = 3235 + 3286*16384 = 53841059, B = 31012450066, arrivals 211/168. -/
theorem cell13_arrivals :
    iter 211 31012450066 = 1 ∧ iter 168 279112050593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31012450066 ↔ P 279112050593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31012450066 ≠ iter k 279112050593 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3286: u = 11427 + 3286*32768 = 107687075, B = 62027755282, arrivals 193/212. -/
theorem cell14_arrivals :
    iter 193 62027755282 = 1 ∧ iter 212 558249797537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62027755282 ↔ P 558249797537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62027755282 ≠ iter k 558249797537 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3286: u = 27811 + 3286*131072 = 430730403, B = 248100712210, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 248100712210 = 1 ∧ iter 195 2232906409889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248100712210 ↔ P 2232906409889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 73, value 11828369. -/
theorem cell16_meet : iter 73 248100712210 = iter 73 2232906409889 := by
  decide +kernel
/-- Cell 17 at j = 3286: u = 224419 + 3286*262144 = 861629603, B = 496298651410, arrivals 215/169. -/
theorem cell17_arrivals :
    iter 215 496298651410 = 1 ∧ iter 169 4466687862689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496298651410 ↔ P 4466687862689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 496298651410 = iter 214 4466687862689 := by
  decide +kernel
/-- Cell 18 at j = 3286: u = 93347 + 3286*524288 = 1722903715, B = 992392539922, arrivals 173/216. -/
theorem cell18_arrivals :
    iter 173 992392539922 = 1 ∧ iter 216 8931532859297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992392539922 ↔ P 8931532859297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 992392539922 ≠ iter k 8931532859297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3286: u = 409824419 + 3286*452984832 = 1488917982371, B = 857616757845778, arrivals 240/183. -/
theorem cell28_arrivals :
    iter 240 857616757845778 = 1 ∧ iter 183 7718550820612001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857616757845778 ↔ P 7718550820612001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 857616757845778 ≠ iter k 7718550820612001 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3286: [3, 4, 5, 6, 10, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 30290194 ≠ iter k 272611745 ∧
    iter k 60578578 ≠ iter k 545207201 ∧
    iter k 121136914 ≠ iter k 1090232225 ∧
    iter k 242327314 ≠ iter k 2180945825 ∧
    iter k 3876417298 ≠ iter k 34887755681 ∧
    iter k 15509516050 ≠ iter k 139585644449 ∧
    iter k 31012450066 ≠ iter k 279112050593 ∧
    iter k 62027755282 ≠ iter k 558249797537 ∧
    iter k 992392539922 ≠ iter k 8931532859297 ∧
    iter k 857616757845778 ≠ iter k 7718550820612001 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3286

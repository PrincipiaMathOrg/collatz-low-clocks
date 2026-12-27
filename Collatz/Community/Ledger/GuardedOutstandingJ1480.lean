set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1480.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1480, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1480 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1480.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1480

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










/-- Cell 0 at j = 1480: u = 0 + 1480*2 = 2960, B = 1705042, arrivals 143/181. -/
theorem cell0_arrivals :
    iter 143 1705042 = 1 ∧ iter 181 15345377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1705042 ↔ P 15345377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 180, value 2. -/
theorem cell0_meet : iter 180 1705042 = iter 180 15345377 := by
  decide +kernel
/-- Cell 1 at j = 1480: u = 1 + 1480*4 = 5921, B = 3410578, arrivals 55/79. -/
theorem cell1_arrivals :
    iter 55 3410578 = 1 ∧ iter 79 30695201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3410578 ↔ P 30695201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 2. -/
theorem cell1_meet : iter 78 3410578 = iter 78 30695201 := by
  decide +kernel
/-- Cell 2 at j = 1480: u = 7 + 1480*8 = 11847, B = 6823954, arrivals 91/156. -/
theorem cell2_arrivals :
    iter 91 6823954 = 1 ∧ iter 156 61415585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6823954 ↔ P 61415585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6823954 ≠ iter k 61415585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1480: u = 11 + 1480*16 = 23691, B = 13646098, arrivals 184/141. -/
theorem cell3_arrivals :
    iter 184 13646098 = 1 ∧ iter 141 122814881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13646098 ↔ P 122814881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13646098 ≠ iter k 122814881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1480: u = 19 + 1480*32 = 47379, B = 27290386, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 27290386 = 1 ∧ iter 120 245613473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27290386 ↔ P 245613473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 324173. -/
theorem cell4_meet : iter 27 27290386 = iter 27 245613473 := by
  decide +kernel
/-- Cell 5 at j = 1480: u = 3 + 1480*64 = 94723, B = 54560530, arrivals 186/186. -/
theorem cell5_arrivals :
    iter 186 54560530 = 1 ∧ iter 186 491044769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54560530 ↔ P 491044769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 11665883. -/
theorem cell5_meet : iter 26 54560530 = iter 26 491044769 := by
  decide +kernel
/-- Cell 6 at j = 1480: u = 99 + 1480*128 = 189539, B = 109174546, arrivals 168/168. -/
theorem cell6_arrivals :
    iter 168 109174546 = 1 ∧ iter 168 982570913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109174546 ↔ P 982570913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 3458252. -/
theorem cell6_meet : iter 24 109174546 = iter 24 982570913 := by
  decide +kernel
/-- Cell 7 at j = 1480: u = 35 + 1480*256 = 378915, B = 218255122, arrivals 169/169. -/
theorem cell7_arrivals :
    iter 169 218255122 = 1 ∧ iter 169 1964296097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218255122 ↔ P 1964296097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21850157. -/
theorem cell7_meet : iter 16 218255122 = iter 16 1964296097 := by
  decide +kernel
/-- Cell 8 at j = 1480: u = 419 + 1480*512 = 758179, B = 436711186, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 436711186 = 1 ∧ iter 97 3930400673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436711186 ↔ P 3930400673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 32790323. -/
theorem cell8_meet : iter 18 436711186 = iter 18 3930400673 := by
  decide +kernel
/-- Cell 9 at j = 1480: u = 675 + 1480*1024 = 1516195, B = 873328402, arrivals 152/87. -/
theorem cell9_arrivals :
    iter 152 873328402 = 1 ∧ iter 87 7859955617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873328402 ↔ P 7859955617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 873328402 ≠ iter k 7859955617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1480: u = 163 + 1480*2048 = 3031203, B = 1745973010, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 1745973010 = 1 ∧ iter 148 15713757089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1745973010 ↔ P 15713757089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 94, value 189848. -/
theorem cell10_meet : iter 94 1745973010 = iter 94 15713757089 := by
  decide +kernel
/-- Cell 11 at j = 1480: u = 1187 + 1480*4096 = 6063267, B = 3492441874, arrivals 89/181. -/
theorem cell11_arrivals :
    iter 89 3492441874 = 1 ∧ iter 181 31431976865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3492441874 ↔ P 31431976865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 3492441874 = iter 180 31431976865 := by
  decide +kernel
/-- Cell 12 at j = 1480: u = 7331 + 1480*8192 = 12131491, B = 6987738898, arrivals 174/166. -/
theorem cell12_arrivals :
    iter 174 6987738898 = 1 ∧ iter 166 62889650081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6987738898 ↔ P 62889650081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 6987738898 = iter 173 62889650081 := by
  decide +kernel
/-- Cell 13 at j = 1480: u = 3235 + 1480*16384 = 24251555, B = 13968895762, arrivals 102/324. -/
theorem cell13_arrivals :
    iter 102 13968895762 = 1 ∧ iter 324 125720061857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13968895762 ↔ P 125720061857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 323, value 2. -/
theorem cell13_meet : iter 323 13968895762 = iter 323 125720061857 := by
  decide +kernel
/-- Cell 14 at j = 1480: u = 11427 + 1480*32768 = 48508067, B = 27940646674, arrivals 152/103. -/
theorem cell14_arrivals :
    iter 152 27940646674 = 1 ∧ iter 103 251465820065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27940646674 ↔ P 251465820065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27940646674 ≠ iter k 251465820065 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1480: u = 27811 + 1480*131072 = 194014371, B = 111752277778, arrivals 105/178. -/
theorem cell16_arrivals :
    iter 105 111752277778 = 1 ∧ iter 178 1005770500001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111752277778 ↔ P 1005770500001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 111752277778 ≠ iter k 1005770500001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1480: u = 224419 + 1480*262144 = 388197539, B = 223601782546, arrivals 106/244. -/
theorem cell17_arrivals :
    iter 106 223601782546 = 1 ∧ iter 244 2012416042913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223601782546 ↔ P 2012416042913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 243, value 2. -/
theorem cell17_meet : iter 243 223601782546 = iter 243 2012416042913 := by
  decide +kernel
/-- Cell 18 at j = 1480: u = 93347 + 1480*524288 = 776039587, B = 446998802194, arrivals 156/156. -/
theorem cell18_arrivals :
    iter 156 446998802194 = 1 ∧ iter 156 4022989219745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446998802194 ↔ P 4022989219745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 41, value 26250518. -/
theorem cell18_meet : iter 41 446998802194 = iter 41 4022989219745 := by
  decide +kernel
/-- Cell 28 at j = 1480: u = 409824419 + 1480*452984832 = 670827375779, B = 386396568448786, arrivals 269/269. -/
theorem cell28_arrivals :
    iter 269 386396568448786 = 1 ∧ iter 269 3477569116039073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386396568448786 ↔ P 3477569116039073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 121021768991. -/
theorem cell28_meet : iter 37 386396568448786 = iter 37 3477569116039073 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1480: [2, 3, 9, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6823954 ≠ iter k 61415585 ∧
    iter k 13646098 ≠ iter k 122814881 ∧
    iter k 873328402 ≠ iter k 7859955617 ∧
    iter k 27940646674 ≠ iter k 251465820065 ∧
    iter k 111752277778 ≠ iter k 1005770500001 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1480

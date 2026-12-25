set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1395.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1395, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1395 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1395.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1395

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










/-- Cell 0 at j = 1395: u = 0 + 1395*2 = 2790, B = 1607122, arrivals 89/97. -/
theorem cell0_arrivals :
    iter 89 1607122 = 1 ∧ iter 97 14464097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1607122 ↔ P 14464097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 1607122 = iter 96 14464097 := by
  decide +kernel
/-- Cell 1 at j = 1395: u = 1 + 1395*4 = 5581, B = 3214738, arrivals 155/155. -/
theorem cell1_arrivals :
    iter 155 3214738 = 1 ∧ iter 155 28932641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3214738 ↔ P 28932641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 5735. -/
theorem cell1_meet : iter 44 3214738 = iter 44 28932641 := by
  decide +kernel
/-- Cell 2 at j = 1395: u = 7 + 1395*8 = 11167, B = 6432274, arrivals 91/175. -/
theorem cell2_arrivals :
    iter 91 6432274 = 1 ∧ iter 175 57890465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6432274 ↔ P 57890465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 6432274 = iter 174 57890465 := by
  decide +kernel
/-- Cell 3 at j = 1395: u = 11 + 1395*16 = 22331, B = 12862738, arrivals 119/149. -/
theorem cell3_arrivals :
    iter 119 12862738 = 1 ∧ iter 149 115764641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12862738 ↔ P 115764641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 12862738 = iter 148 115764641 := by
  decide +kernel
/-- Cell 4 at j = 1395: u = 19 + 1395*32 = 44659, B = 25723666, arrivals 223/150. -/
theorem cell4_arrivals :
    iter 223 25723666 = 1 ∧ iter 150 231512993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25723666 ↔ P 231512993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25723666 ≠ iter k 231512993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1395: u = 3 + 1395*64 = 89283, B = 51427090, arrivals 102/197. -/
theorem cell5_arrivals :
    iter 102 51427090 = 1 ∧ iter 197 462843809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51427090 ↔ P 462843809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 51427090 ≠ iter k 462843809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1395: u = 99 + 1395*128 = 178659, B = 102907666, arrivals 160/160. -/
theorem cell6_arrivals :
    iter 160 102907666 = 1 ∧ iter 160 926168993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102907666 ↔ P 926168993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 73, value 4907. -/
theorem cell6_meet : iter 73 102907666 = iter 73 926168993 := by
  decide +kernel
/-- Cell 7 at j = 1395: u = 35 + 1395*256 = 357155, B = 205721362, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 205721362 = 1 ∧ iter 180 1851492257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205721362 ↔ P 1851492257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 69509360. -/
theorem cell7_meet : iter 19 205721362 = iter 19 1851492257 := by
  decide +kernel
/-- Cell 8 at j = 1395: u = 419 + 1395*512 = 714659, B = 411643666, arrivals 162/143. -/
theorem cell8_arrivals :
    iter 162 411643666 = 1 ∧ iter 143 3704792993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411643666 ↔ P 3704792993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 411643666 ≠ iter k 3704792993 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1395: u = 675 + 1395*1024 = 1429155, B = 823193362, arrivals 125/163. -/
theorem cell9_arrivals :
    iter 125 823193362 = 1 ∧ iter 163 7408740257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823193362 ↔ P 7408740257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 823193362 = iter 162 7408740257 := by
  decide +kernel
/-- Cell 10 at j = 1395: u = 163 + 1395*2048 = 2857123, B = 1645702930, arrivals 267/256. -/
theorem cell10_arrivals :
    iter 267 1645702930 = 1 ∧ iter 256 14811326369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1645702930 ↔ P 14811326369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1645702930 ≠ iter k 14811326369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1395: u = 1187 + 1395*4096 = 5715107, B = 3291901714, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 3291901714 = 1 ∧ iter 184 29627115425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3291901714 ↔ P 29627115425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 881813. -/
theorem cell11_meet : iter 61 3291901714 = iter 61 29627115425 := by
  decide +kernel
/-- Cell 12 at j = 1395: u = 7331 + 1395*8192 = 11435171, B = 6586658578, arrivals 147/147. -/
theorem cell12_arrivals :
    iter 147 6586658578 = 1 ∧ iter 147 59279927201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6586658578 ↔ P 59279927201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 97, value 805727. -/
theorem cell12_meet : iter 97 6586658578 = iter 97 59279927201 := by
  decide +kernel
/-- Cell 13 at j = 1395: u = 3235 + 1395*16384 = 22858915, B = 13166735122, arrivals 205/297. -/
theorem cell13_arrivals :
    iter 205 13166735122 = 1 ∧ iter 297 118500616097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13166735122 ↔ P 118500616097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 296, value 2. -/
theorem cell13_meet : iter 296 13166735122 = iter 296 118500616097 := by
  decide +kernel
/-- Cell 14 at j = 1395: u = 11427 + 1395*32768 = 45722787, B = 26336325394, arrivals 271/271. -/
theorem cell14_arrivals :
    iter 271 26336325394 = 1 ∧ iter 271 237026928545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26336325394 ↔ P 237026928545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 89, value 1131320. -/
theorem cell14_meet : iter 89 26336325394 = iter 89 237026928545 := by
  decide +kernel
/-- Cell 16 at j = 1395: u = 27811 + 1395*131072 = 182873251, B = 105334992658, arrivals 113/113. -/
theorem cell16_arrivals :
    iter 113 105334992658 = 1 ∧ iter 113 948014933921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105334992658 ↔ P 948014933921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 703820036. -/
theorem cell16_meet : iter 31 105334992658 = iter 31 948014933921 := by
  decide +kernel
/-- Cell 17 at j = 1395: u = 224419 + 1395*262144 = 365915299, B = 210767212306, arrivals 190/263. -/
theorem cell17_arrivals :
    iter 190 210767212306 = 1 ∧ iter 263 1896904910753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210767212306 ↔ P 1896904910753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 210767212306 ≠ iter k 1896904910753 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1395: u = 93347 + 1395*524288 = 731475107, B = 421329661714, arrivals 237/237. -/
theorem cell18_arrivals :
    iter 237 421329661714 = 1 ∧ iter 237 3791966955425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421329661714 ↔ P 3791966955425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 6905. -/
theorem cell18_meet : iter 159 421329661714 = iter 159 3791966955425 := by
  decide +kernel
/-- Cell 28 at j = 1395: u = 409824419 + 1395*452984832 = 632323665059, B = 364218431074066, arrivals 242/307. -/
theorem cell28_arrivals :
    iter 242 364218431074066 = 1 ∧ iter 307 3277965879666593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364218431074066 ↔ P 3277965879666593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 364218431074066 ≠ iter k 3277965879666593 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1395: [4, 5, 8, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 25723666 ≠ iter k 231512993 ∧
    iter k 51427090 ≠ iter k 462843809 ∧
    iter k 411643666 ≠ iter k 3704792993 ∧
    iter k 1645702930 ≠ iter k 14811326369 ∧
    iter k 210767212306 ≠ iter k 1896904910753 ∧
    iter k 364218431074066 ≠ iter k 3277965879666593 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1395

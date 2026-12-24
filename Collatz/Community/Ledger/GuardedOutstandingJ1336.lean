set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1336.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1336, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1336 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1336.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1336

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










/-- Cell 0 at j = 1336: u = 0 + 1336*2 = 2672, B = 1539154, arrivals 119/89. -/
theorem cell0_arrivals :
    iter 119 1539154 = 1 ∧ iter 89 13852385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1539154 ↔ P 13852385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 1539154 = iter 118 13852385 := by
  decide +kernel
/-- Cell 1 at j = 1336: u = 1 + 1336*4 = 5345, B = 3078802, arrivals 123/147. -/
theorem cell1_arrivals :
    iter 123 3078802 = 1 ∧ iter 147 27709217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3078802 ↔ P 27709217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 3078802 = iter 146 27709217 := by
  decide +kernel
/-- Cell 2 at j = 1336: u = 7 + 1336*8 = 10695, B = 6160402, arrivals 75/110. -/
theorem cell2_arrivals :
    iter 75 6160402 = 1 ∧ iter 110 55443617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6160402 ↔ P 55443617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6160402 ≠ iter k 55443617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1336: u = 11 + 1336*16 = 21387, B = 12318994, arrivals 176/214. -/
theorem cell3_arrivals :
    iter 176 12318994 = 1 ∧ iter 214 110870945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12318994 ↔ P 110870945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 213, value 2. -/
theorem cell3_meet : iter 213 12318994 = iter 213 110870945 := by
  decide +kernel
/-- Cell 4 at j = 1336: u = 19 + 1336*32 = 42771, B = 24636178, arrivals 142/93. -/
theorem cell4_arrivals :
    iter 142 24636178 = 1 ∧ iter 93 221725601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24636178 ↔ P 221725601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24636178 ≠ iter k 221725601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1336: u = 3 + 1336*64 = 85507, B = 49252114, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 49252114 = 1 ∧ iter 143 443269025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49252114 ↔ P 443269025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 3162827. -/
theorem cell5_meet : iter 42 49252114 = iter 42 443269025 := by
  decide +kernel
/-- Cell 6 at j = 1336: u = 99 + 1336*128 = 171107, B = 98557714, arrivals 160/171. -/
theorem cell6_arrivals :
    iter 160 98557714 = 1 ∧ iter 171 887019425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98557714 ↔ P 887019425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 98557714 ≠ iter k 887019425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1336: u = 35 + 1336*256 = 342051, B = 197021458, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 197021458 = 1 ∧ iter 88 1773193121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197021458 ↔ P 1773193121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19724393. -/
theorem cell7_meet : iter 16 197021458 = iter 16 1773193121 := by
  decide +kernel
/-- Cell 8 at j = 1336: u = 419 + 1336*512 = 684451, B = 394243858, arrivals 62/62. -/
theorem cell8_arrivals :
    iter 62 394243858 = 1 ∧ iter 62 3548194721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394243858 ↔ P 3548194721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 29601677. -/
theorem cell8_meet : iter 18 394243858 = iter 18 3548194721 := by
  decide +kernel
/-- Cell 9 at j = 1336: u = 675 + 1336*1024 = 1368739, B = 788393746, arrivals 82/147. -/
theorem cell9_arrivals :
    iter 82 788393746 = 1 ∧ iter 147 7095543713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788393746 ↔ P 7095543713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 788393746 ≠ iter k 7095543713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1336: u = 163 + 1336*2048 = 2736291, B = 1576103698, arrivals 99/156. -/
theorem cell10_arrivals :
    iter 99 1576103698 = 1 ∧ iter 156 14184933281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1576103698 ↔ P 14184933281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1576103698 ≠ iter k 14184933281 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1336: u = 1187 + 1336*4096 = 5473443, B = 3152703250, arrivals 119/149. -/
theorem cell11_arrivals :
    iter 119 3152703250 = 1 ∧ iter 149 28374329249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3152703250 ↔ P 28374329249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 3152703250 = iter 148 28374329249 := by
  decide +kernel
/-- Cell 12 at j = 1336: u = 7331 + 1336*8192 = 10951843, B = 6308261650, arrivals 223/223. -/
theorem cell12_arrivals :
    iter 223 6308261650 = 1 ∧ iter 223 56774354849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6308261650 ↔ P 56774354849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 86, value 722621. -/
theorem cell12_meet : iter 86 6308261650 = iter 86 56774354849 := by
  decide +kernel
/-- Cell 13 at j = 1336: u = 3235 + 1336*16384 = 21892259, B = 12609941266, arrivals 94/151. -/
theorem cell13_arrivals :
    iter 94 12609941266 = 1 ∧ iter 151 113489471393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12609941266 ↔ P 113489471393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12609941266 ≠ iter k 113489471393 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1336: u = 11427 + 1336*32768 = 43789475, B = 25222737682, arrivals 87/125. -/
theorem cell14_arrivals :
    iter 87 25222737682 = 1 ∧ iter 125 227004639137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25222737682 ↔ P 227004639137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 124, value 2. -/
theorem cell14_meet : iter 124 25222737682 = iter 124 227004639137 := by
  decide +kernel
/-- Cell 16 at j = 1336: u = 27811 + 1336*131072 = 175140003, B = 100880641810, arrivals 154/170. -/
theorem cell16_arrivals :
    iter 154 100880641810 = 1 ∧ iter 170 907925776289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100880641810 ↔ P 907925776289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 100880641810 = iter 169 907925776289 := by
  decide +kernel
/-- Cell 17 at j = 1336: u = 224419 + 1336*262144 = 350448803, B = 201858510610, arrivals 125/228. -/
theorem cell17_arrivals :
    iter 125 201858510610 = 1 ∧ iter 228 1816726595489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201858510610 ↔ P 1816726595489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 201858510610 ≠ iter k 1816726595489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1336: u = 93347 + 1336*524288 = 700542115, B = 403512258322, arrivals 126/229. -/
theorem cell18_arrivals :
    iter 126 403512258322 = 1 ∧ iter 229 3631610324897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403512258322 ↔ P 3631610324897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 403512258322 ≠ iter k 3631610324897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1336: u = 409824419 + 1336*452984832 = 605597559971, B = 348824194543378, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 348824194543378 = 1 ∧ iter 234 3139417750890401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348824194543378 ↔ P 3139417750890401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 111, value 289376. -/
theorem cell28_meet : iter 111 348824194543378 = iter 111 3139417750890401 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1336: [2, 4, 6, 9, 10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6160402 ≠ iter k 55443617 ∧
    iter k 24636178 ≠ iter k 221725601 ∧
    iter k 98557714 ≠ iter k 887019425 ∧
    iter k 788393746 ≠ iter k 7095543713 ∧
    iter k 1576103698 ≠ iter k 14184933281 ∧
    iter k 12609941266 ≠ iter k 113489471393 ∧
    iter k 201858510610 ≠ iter k 1816726595489 ∧
    iter k 403512258322 ≠ iter k 3631610324897 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1336

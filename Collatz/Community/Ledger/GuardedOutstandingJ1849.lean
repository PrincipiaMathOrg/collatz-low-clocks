set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1849.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1849, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1849 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1849.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1849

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










/-- Cell 0 at j = 1849: u = 0 + 1849*2 = 3698, B = 2130130, arrivals 67/72. -/
theorem cell0_arrivals :
    iter 67 2130130 = 1 ∧ iter 72 19171169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2130130 ↔ P 19171169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2130130 ≠ iter k 19171169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1849: u = 1 + 1849*4 = 7397, B = 4260754, arrivals 84/92. -/
theorem cell1_arrivals :
    iter 84 4260754 = 1 ∧ iter 92 38346785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4260754 ↔ P 38346785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 91, value 2. -/
theorem cell1_meet : iter 91 4260754 = iter 91 38346785 := by
  decide +kernel
/-- Cell 2 at j = 1849: u = 7 + 1849*8 = 14799, B = 8524306, arrivals 131/112. -/
theorem cell2_arrivals :
    iter 131 8524306 = 1 ∧ iter 112 76718753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8524306 ↔ P 76718753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8524306 ≠ iter k 76718753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1849: u = 11 + 1849*16 = 29595, B = 17046802, arrivals 86/70. -/
theorem cell3_arrivals :
    iter 86 17046802 = 1 ∧ iter 70 153421217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17046802 ↔ P 153421217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 85, value 2. -/
theorem cell3_meet : iter 85 17046802 = iter 85 153421217 := by
  decide +kernel
/-- Cell 4 at j = 1849: u = 19 + 1849*32 = 59187, B = 34091794, arrivals 103/244. -/
theorem cell4_arrivals :
    iter 103 34091794 = 1 ∧ iter 244 306826145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34091794 ↔ P 306826145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34091794 ≠ iter k 306826145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1849: u = 3 + 1849*64 = 118339, B = 68163346, arrivals 161/180. -/
theorem cell5_arrivals :
    iter 161 68163346 = 1 ∧ iter 180 613470113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68163346 ↔ P 613470113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 68163346 ≠ iter k 613470113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1849: u = 99 + 1849*128 = 236771, B = 136380178, arrivals 200/200. -/
theorem cell6_arrivals :
    iter 200 136380178 = 1 ∧ iter 200 1227421601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136380178 ↔ P 1227421601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 15360095. -/
theorem cell6_meet : iter 19 136380178 = iter 19 1227421601 := by
  decide +kernel
/-- Cell 7 at j = 1849: u = 35 + 1849*256 = 473379, B = 272666386, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 272666386 = 1 ∧ iter 109 2453997473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272666386 ↔ P 2453997473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 40946141. -/
theorem cell7_meet : iter 17 272666386 = iter 17 2453997473 := by
  decide +kernel
/-- Cell 8 at j = 1849: u = 419 + 1849*512 = 947107, B = 545533714, arrivals 156/107. -/
theorem cell8_arrivals :
    iter 156 545533714 = 1 ∧ iter 107 4909803425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545533714 ↔ P 4909803425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 545533714 ≠ iter k 4909803425 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1849: u = 675 + 1849*1024 = 1894051, B = 1090973458, arrivals 165/76. -/
theorem cell9_arrivals :
    iter 165 1090973458 = 1 ∧ iter 76 9818761121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090973458 ↔ P 9818761121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1090973458 ≠ iter k 9818761121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1849: u = 163 + 1849*2048 = 3786915, B = 2181263122, arrivals 177/93. -/
theorem cell10_arrivals :
    iter 177 2181263122 = 1 ∧ iter 93 19631368097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2181263122 ↔ P 19631368097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 2181263122 = iter 176 19631368097 := by
  decide +kernel
/-- Cell 11 at j = 1849: u = 1187 + 1849*4096 = 7574691, B = 4363022098, arrivals 94/159. -/
theorem cell11_arrivals :
    iter 94 4363022098 = 1 ∧ iter 159 39267198881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4363022098 ↔ P 39267198881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4363022098 ≠ iter k 39267198881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1849: u = 7331 + 1849*8192 = 15154339, B = 8728899346, arrivals 95/252. -/
theorem cell12_arrivals :
    iter 95 8728899346 = 1 ∧ iter 252 78560094113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8728899346 ↔ P 78560094113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8728899346 ≠ iter k 78560094113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1849: u = 3235 + 1849*16384 = 30297251, B = 17451216658, arrivals 188/207. -/
theorem cell13_arrivals :
    iter 188 17451216658 = 1 ∧ iter 207 157060949921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17451216658 ↔ P 157060949921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17451216658 ≠ iter k 157060949921 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1849: u = 11427 + 1849*32768 = 60599459, B = 34905288466, arrivals 165/165. -/
theorem cell14_arrivals :
    iter 165 34905288466 = 1 ∧ iter 165 314147596193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34905288466 ↔ P 314147596193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 147, value 1073. -/
theorem cell14_meet : iter 147 34905288466 = iter 147 314147596193 := by
  decide +kernel
/-- Cell 16 at j = 1849: u = 27811 + 1849*131072 = 242379939, B = 139610844946, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 139610844946 = 1 ∧ iter 118 1256497604513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139610844946 ↔ P 1256497604513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 21863486. -/
theorem cell16_meet : iter 38 139610844946 = iter 38 1256497604513 := by
  decide +kernel
/-- Cell 17 at j = 1849: u = 224419 + 1849*262144 = 484928675, B = 279318916882, arrivals 165/116. -/
theorem cell17_arrivals :
    iter 165 279318916882 = 1 ∧ iter 116 2513870251937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279318916882 ↔ P 2513870251937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 279318916882 ≠ iter k 2513870251937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1849: u = 93347 + 1849*524288 = 969501859, B = 558433070866, arrivals 193/193. -/
theorem cell18_arrivals :
    iter 193 558433070866 = 1 ∧ iter 193 5025897637793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558433070866 ↔ P 5025897637793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 112, value 6257. -/
theorem cell18_meet : iter 112 558433070866 = iter 112 5025897637793 := by
  decide +kernel
/-- Cell 28 at j = 1849: u = 409824419 + 1849*452984832 = 837978778787, B = 482675776581394, arrivals 217/217. -/
theorem cell28_arrivals :
    iter 217 482675776581394 = 1 ∧ iter 217 4344081989232545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482675776581394 ↔ P 4344081989232545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 98, value 166652. -/
theorem cell28_meet : iter 98 482675776581394 = iter 98 4344081989232545 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1849: [0, 2, 4, 5, 8, 9, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2130130 ≠ iter k 19171169 ∧
    iter k 8524306 ≠ iter k 76718753 ∧
    iter k 34091794 ≠ iter k 306826145 ∧
    iter k 68163346 ≠ iter k 613470113 ∧
    iter k 545533714 ≠ iter k 4909803425 ∧
    iter k 1090973458 ≠ iter k 9818761121 ∧
    iter k 4363022098 ≠ iter k 39267198881 ∧
    iter k 8728899346 ≠ iter k 78560094113 ∧
    iter k 17451216658 ≠ iter k 157060949921 ∧
    iter k 279318916882 ≠ iter k 2513870251937 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1849

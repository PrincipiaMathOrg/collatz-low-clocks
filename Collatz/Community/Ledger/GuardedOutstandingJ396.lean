set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 396.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 396, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 396 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 396.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ396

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










/-- Cell 0 at j = 396: u = 0 + 396*2 = 792, B = 456274, arrivals 149/252. -/
theorem cell0_arrivals :
    iter 149 456274 = 1 ∧ iter 252 4106465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456274 ↔ P 4106465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 456274 ≠ iter k 4106465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 396: u = 1 + 396*4 = 1585, B = 913042, arrivals 74/215. -/
theorem cell1_arrivals :
    iter 74 913042 = 1 ∧ iter 215 8217377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913042 ↔ P 8217377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 913042 ≠ iter k 8217377 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 396: u = 7 + 396*8 = 3175, B = 1828882, arrivals 170/132. -/
theorem cell2_arrivals :
    iter 170 1828882 = 1 ∧ iter 132 16459937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1828882 ↔ P 16459937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 1828882 = iter 169 16459937 := by
  decide +kernel
/-- Cell 3 at j = 396: u = 11 + 396*16 = 6347, B = 3655954, arrivals 98/98. -/
theorem cell3_arrivals :
    iter 98 3655954 = 1 ∧ iter 98 32903585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3655954 ↔ P 32903585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 264122. -/
theorem cell3_meet : iter 45 3655954 = iter 45 32903585 := by
  decide +kernel
/-- Cell 4 at j = 396: u = 19 + 396*32 = 12691, B = 7310098, arrivals 107/99. -/
theorem cell4_arrivals :
    iter 107 7310098 = 1 ∧ iter 99 65790881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7310098 ↔ P 65790881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 7310098 = iter 106 65790881 := by
  decide +kernel
/-- Cell 5 at j = 396: u = 3 + 396*64 = 25347, B = 14599954, arrivals 97/108. -/
theorem cell5_arrivals :
    iter 97 14599954 = 1 ∧ iter 108 131399585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14599954 ↔ P 131399585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 14599954 ≠ iter k 131399585 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 396: u = 99 + 396*128 = 50787, B = 29253394, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 29253394 = 1 ∧ iter 136 263280545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29253394 ↔ P 263280545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 1647362. -/
theorem cell6_meet : iter 20 29253394 = iter 20 263280545 := by
  decide +kernel
/-- Cell 7 at j = 396: u = 35 + 396*256 = 101411, B = 58412818, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 58412818 = 1 ∧ iter 118 525715361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58412818 ↔ P 525715361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5847878. -/
theorem cell7_meet : iter 16 58412818 = iter 16 525715361 := by
  decide +kernel
/-- Cell 8 at j = 396: u = 419 + 396*512 = 203171, B = 117026578, arrivals 138/149. -/
theorem cell8_arrivals :
    iter 138 117026578 = 1 ∧ iter 149 1053239201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117026578 ↔ P 1053239201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 117026578 ≠ iter k 1053239201 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 396: u = 675 + 396*1024 = 406179, B = 233959186, arrivals 104/150. -/
theorem cell9_arrivals :
    iter 104 233959186 = 1 ∧ iter 150 2105632673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233959186 ↔ P 2105632673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 149, value 2. -/
theorem cell9_meet : iter 149 233959186 = iter 149 2105632673 := by
  decide +kernel
/-- Cell 10 at j = 396: u = 163 + 396*2048 = 811171, B = 467234578, arrivals 167/159. -/
theorem cell10_arrivals :
    iter 167 467234578 = 1 ∧ iter 159 4205111201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467234578 ↔ P 4205111201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 467234578 = iter 166 4205111201 := by
  decide +kernel
/-- Cell 11 at j = 396: u = 1187 + 396*4096 = 1623203, B = 934965010, arrivals 103/122. -/
theorem cell11_arrivals :
    iter 103 934965010 = 1 ∧ iter 122 8414685089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934965010 ↔ P 8414685089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 934965010 ≠ iter k 8414685089 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 396: u = 7331 + 396*8192 = 3251363, B = 1872785170, arrivals 180/153. -/
theorem cell12_arrivals :
    iter 180 1872785170 = 1 ∧ iter 153 16855066529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1872785170 ↔ P 16855066529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1872785170 ≠ iter k 16855066529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 396: u = 3235 + 396*16384 = 6491299, B = 3738988306, arrivals 162/138. -/
theorem cell13_arrivals :
    iter 162 3738988306 = 1 ∧ iter 138 33650894753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3738988306 ↔ P 33650894753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 3738988306 = iter 161 33650894753 := by
  decide +kernel
/-- Cell 14 at j = 396: u = 11427 + 396*32768 = 12987555, B = 7480831762, arrivals 106/171. -/
theorem cell14_arrivals :
    iter 106 7480831762 = 1 ∧ iter 171 67327485857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7480831762 ↔ P 67327485857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7480831762 ≠ iter k 67327485857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 396: u = 27811 + 396*131072 = 51932323, B = 29913018130, arrivals 276/276. -/
theorem cell16_arrivals :
    iter 276 29913018130 = 1 ∧ iter 276 269217163169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29913018130 ↔ P 269217163169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 144232103. -/
theorem cell16_meet : iter 60 29913018130 = iter 60 269217163169 := by
  decide +kernel
/-- Cell 17 at j = 396: u = 224419 + 396*262144 = 104033443, B = 59923263250, arrivals 109/242. -/
theorem cell17_arrivals :
    iter 109 59923263250 = 1 ∧ iter 242 539309369249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59923263250 ↔ P 539309369249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 59923263250 ≠ iter k 539309369249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 396: u = 93347 + 396*524288 = 207711395, B = 119641763602, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 119641763602 = 1 ∧ iter 175 1076775872417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119641763602 ↔ P 1076775872417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 37983782. -/
theorem cell18_meet : iter 56 119641763602 = iter 56 1076775872417 := by
  decide +kernel
/-- Cell 28 at j = 396: u = 409824419 + 396*452984832 = 179791817891, B = 103560087105298, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 103560087105298 = 1 ∧ iter 161 932040783947681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103560087105298 ↔ P 932040783947681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 18245054702. -/
theorem cell28_meet : iter 41 103560087105298 = iter 41 932040783947681 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 396: [0, 1, 5, 8, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 456274 ≠ iter k 4106465 ∧
    iter k 913042 ≠ iter k 8217377 ∧
    iter k 14599954 ≠ iter k 131399585 ∧
    iter k 117026578 ≠ iter k 1053239201 ∧
    iter k 934965010 ≠ iter k 8414685089 ∧
    iter k 1872785170 ≠ iter k 16855066529 ∧
    iter k 7480831762 ≠ iter k 67327485857 ∧
    iter k 59923263250 ≠ iter k 539309369249 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ396

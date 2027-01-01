set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3937.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3937, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3937 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3937.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3937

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










/-- Cell 0 at j = 3937: u = 0 + 3937*2 = 7874, B = 4535506, arrivals 127/203. -/
theorem cell0_arrivals :
    iter 127 4535506 = 1 ∧ iter 203 40819553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4535506 ↔ P 40819553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 202, value 2. -/
theorem cell0_meet : iter 202 4535506 = iter 202 40819553 := by
  decide +kernel
/-- Cell 1 at j = 3937: u = 1 + 3937*4 = 15749, B = 9071506, arrivals 63/139. -/
theorem cell1_arrivals :
    iter 63 9071506 = 1 ∧ iter 139 81643553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9071506 ↔ P 81643553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 9071506 = iter 138 81643553 := by
  decide +kernel
/-- Cell 2 at j = 3937: u = 7 + 3937*8 = 31503, B = 18145810, arrivals 91/167. -/
theorem cell2_arrivals :
    iter 91 18145810 = 1 ∧ iter 167 163312289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18145810 ↔ P 163312289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 18145810 = iter 166 163312289 := by
  decide +kernel
/-- Cell 3 at j = 3937: u = 11 + 3937*16 = 63003, B = 36289810, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 36289810 = 1 ∧ iter 168 326608289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36289810 ↔ P 326608289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 484958. -/
theorem cell3_meet : iter 30 36289810 = iter 30 326608289 := by
  decide +kernel
/-- Cell 4 at j = 3937: u = 19 + 3937*32 = 126003, B = 72577810, arrivals 169/169. -/
theorem cell4_arrivals :
    iter 169 72577810 = 1 ∧ iter 169 653200289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72577810 ↔ P 653200289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 73, value 10388. -/
theorem cell4_meet : iter 73 72577810 = iter 73 653200289 := by
  decide +kernel
/-- Cell 5 at j = 3937: u = 3 + 3937*64 = 251971, B = 145135378, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 145135378 = 1 ∧ iter 132 1306218401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145135378 ↔ P 1306218401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 13792079. -/
theorem cell5_meet : iter 24 145135378 = iter 24 1306218401 := by
  decide +kernel
/-- Cell 6 at j = 3937: u = 99 + 3937*128 = 504035, B = 290324242, arrivals 209/179. -/
theorem cell6_arrivals :
    iter 209 290324242 = 1 ∧ iter 179 2612918177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290324242 ↔ P 2612918177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 208, value 2. -/
theorem cell6_meet : iter 208 290324242 = iter 208 2612918177 := by
  decide +kernel
/-- Cell 7 at j = 3937: u = 35 + 3937*256 = 1007907, B = 580554514, arrivals 237/237. -/
theorem cell7_arrivals :
    iter 237 580554514 = 1 ∧ iter 237 5224990625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580554514 ↔ P 5224990625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 87181508. -/
theorem cell7_meet : iter 17 580554514 = iter 17 5224990625 := by
  decide +kernel
/-- Cell 8 at j = 3937: u = 419 + 3937*512 = 2016163, B = 1161309970, arrivals 257/173. -/
theorem cell8_arrivals :
    iter 257 1161309970 = 1 ∧ iter 173 10451789729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1161309970 ↔ P 10451789729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 256, value 2. -/
theorem cell8_meet : iter 256 1161309970 = iter 256 10451789729 := by
  decide +kernel
/-- Cell 9 at j = 3937: u = 675 + 3937*1024 = 4032163, B = 2322525970, arrivals 212/212. -/
theorem cell9_arrivals :
    iter 212 2322525970 = 1 ∧ iter 212 20902733729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2322525970 ↔ P 20902733729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 147138302. -/
theorem cell9_meet : iter 23 2322525970 = iter 23 20902733729 := by
  decide +kernel
/-- Cell 10 at j = 3937: u = 163 + 3937*2048 = 8063139, B = 4644368146, arrivals 175/99. -/
theorem cell10_arrivals :
    iter 175 4644368146 = 1 ∧ iter 99 41799313313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4644368146 ↔ P 41799313313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4644368146 = iter 174 41799313313 := by
  decide +kernel
/-- Cell 11 at j = 3937: u = 1187 + 3937*4096 = 16127139, B = 9289232146, arrivals 214/241. -/
theorem cell11_arrivals :
    iter 214 9289232146 = 1 ∧ iter 241 83603089313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9289232146 ↔ P 83603089313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9289232146 ≠ iter k 83603089313 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3937: u = 7331 + 3937*8192 = 32259235, B = 18581319442, arrivals 101/242. -/
theorem cell12_arrivals :
    iter 101 18581319442 = 1 ∧ iter 242 167231874977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18581319442 ↔ P 167231874977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18581319442 ≠ iter k 167231874977 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3937: u = 3235 + 3937*16384 = 64507043, B = 37156056850, arrivals 140/243. -/
theorem cell13_arrivals :
    iter 140 37156056850 = 1 ∧ iter 243 334404511649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37156056850 ↔ P 334404511649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37156056850 ≠ iter k 334404511649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3937: u = 11427 + 3937*32768 = 129019043, B = 74314968850, arrivals 244/152. -/
theorem cell14_arrivals :
    iter 244 74314968850 = 1 ∧ iter 152 668834719649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74314968850 ↔ P 668834719649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 74314968850 = iter 243 668834719649 := by
  decide +kernel
/-- Cell 16 at j = 3937: u = 27811 + 3937*131072 = 516058275, B = 297249566482, arrivals 246/246. -/
theorem cell16_arrivals :
    iter 246 297249566482 = 1 ∧ iter 246 2675246098337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297249566482 ↔ P 2675246098337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 79, value 5978711. -/
theorem cell16_meet : iter 79 297249566482 = iter 79 2675246098337 := by
  decide +kernel
/-- Cell 17 at j = 3937: u = 224419 + 3937*262144 = 1032285347, B = 594596359954, arrivals 220/220. -/
theorem cell17_arrivals :
    iter 220 594596359954 = 1 ∧ iter 220 5351367239585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594596359954 ↔ P 5351367239585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 127, value 1334. -/
theorem cell17_meet : iter 127 594596359954 = iter 127 5351367239585 := by
  decide +kernel
/-- Cell 18 at j = 3937: u = 93347 + 3937*524288 = 2064215203, B = 1188987957010, arrivals 191/221. -/
theorem cell18_arrivals :
    iter 191 1188987957010 = 1 ∧ iter 221 10700891613089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1188987957010 ↔ P 10700891613089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1188987957010 = iter 220 10700891613089 := by
  decide +kernel
/-- Cell 28 at j = 3937: u = 409824419 + 3937*452984832 = 1783811108003, B = 1027475198209810, arrivals 196/253. -/
theorem cell28_arrivals :
    iter 196 1027475198209810 = 1 ∧ iter 253 9247276783888289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027475198209810 ↔ P 9247276783888289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1027475198209810 ≠ iter k 9247276783888289 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3937: [11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9289232146 ≠ iter k 83603089313 ∧
    iter k 18581319442 ≠ iter k 167231874977 ∧
    iter k 37156056850 ≠ iter k 334404511649 ∧
    iter k 1027475198209810 ≠ iter k 9247276783888289 :=
  ⟨cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3937

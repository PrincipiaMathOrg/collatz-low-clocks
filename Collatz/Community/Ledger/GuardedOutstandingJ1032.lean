set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1032.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1032, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1032 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1032.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1032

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










/-- Cell 0 at j = 1032: u = 0 + 1032*2 = 2064, B = 1188946, arrivals 152/114. -/
theorem cell0_arrivals :
    iter 152 1188946 = 1 ∧ iter 114 10700513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1188946 ↔ P 10700513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 1188946 = iter 151 10700513 := by
  decide +kernel
/-- Cell 1 at j = 1032: u = 1 + 1032*4 = 4129, B = 2378386, arrivals 96/115. -/
theorem cell1_arrivals :
    iter 96 2378386 = 1 ∧ iter 115 21405473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2378386 ↔ P 21405473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2378386 ≠ iter k 21405473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1032: u = 7 + 1032*8 = 8263, B = 4759570, arrivals 135/135. -/
theorem cell2_arrivals :
    iter 135 4759570 = 1 ∧ iter 135 42836129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4759570 ↔ P 42836129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 57, value 61199. -/
theorem cell2_meet : iter 57 4759570 = iter 57 42836129 := by
  decide +kernel
/-- Cell 3 at j = 1032: u = 11 + 1032*16 = 16523, B = 9517330, arrivals 71/136. -/
theorem cell3_arrivals :
    iter 71 9517330 = 1 ∧ iter 136 85655969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9517330 ↔ P 85655969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9517330 ≠ iter k 85655969 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1032: u = 19 + 1032*32 = 33043, B = 19032850, arrivals 118/102. -/
theorem cell4_arrivals :
    iter 118 19032850 = 1 ∧ iter 102 171295649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19032850 ↔ P 171295649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 19032850 = iter 117 171295649 := by
  decide +kernel
/-- Cell 5 at j = 1032: u = 3 + 1032*64 = 66051, B = 38045458, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 38045458 = 1 ∧ iter 111 342409121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38045458 ↔ P 342409121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 1715915. -/
theorem cell5_meet : iter 33 38045458 = iter 33 342409121 := by
  decide +kernel
/-- Cell 6 at j = 1032: u = 99 + 1032*128 = 132195, B = 76144402, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 76144402 = 1 ∧ iter 139 685299617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76144402 ↔ P 685299617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 1526330. -/
theorem cell6_meet : iter 31 76144402 = iter 31 685299617 := by
  decide +kernel
/-- Cell 7 at j = 1032: u = 35 + 1032*256 = 264227, B = 152194834, arrivals 197/197. -/
theorem cell7_arrivals :
    iter 197 152194834 = 1 ∧ iter 197 1369753505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152194834 ↔ P 1369753505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15236669. -/
theorem cell7_meet : iter 16 152194834 = iter 16 1369753505 := by
  decide +kernel
/-- Cell 8 at j = 1032: u = 419 + 1032*512 = 528803, B = 304590610, arrivals 60/60. -/
theorem cell8_arrivals :
    iter 60 304590610 = 1 ∧ iter 60 2741315489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304590610 ↔ P 2741315489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 22870091. -/
theorem cell8_meet : iter 18 304590610 = iter 18 2741315489 := by
  decide +kernel
/-- Cell 9 at j = 1032: u = 675 + 1032*1024 = 1057443, B = 609087250, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 609087250 = 1 ∧ iter 142 5481785249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609087250 ↔ P 5481785249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 12862442. -/
theorem cell9_meet : iter 23 609087250 = iter 23 5481785249 := by
  decide +kernel
/-- Cell 10 at j = 1032: u = 163 + 1032*2048 = 2113699, B = 1217490706, arrivals 116/192. -/
theorem cell10_arrivals :
    iter 116 1217490706 = 1 ∧ iter 192 10957416353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217490706 ↔ P 10957416353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 1217490706 = iter 191 10957416353 := by
  decide +kernel
/-- Cell 11 at j = 1032: u = 1187 + 1032*4096 = 4228259, B = 2435477266, arrivals 125/177. -/
theorem cell11_arrivals :
    iter 125 2435477266 = 1 ∧ iter 177 21919295393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2435477266 ↔ P 21919295393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 2435477266 = iter 176 21919295393 := by
  decide +kernel
/-- Cell 12 at j = 1032: u = 7331 + 1032*8192 = 8461475, B = 4873809682, arrivals 80/110. -/
theorem cell12_arrivals :
    iter 80 4873809682 = 1 ∧ iter 110 43864287137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4873809682 ↔ P 43864287137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 109, value 2. -/
theorem cell12_meet : iter 109 4873809682 = iter 109 43864287137 := by
  decide +kernel
/-- Cell 13 at j = 1032: u = 3235 + 1032*16384 = 16911523, B = 9741037330, arrivals 111/203. -/
theorem cell13_arrivals :
    iter 111 9741037330 = 1 ∧ iter 203 87669335969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9741037330 ↔ P 87669335969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 9741037330 = iter 202 87669335969 := by
  decide +kernel
/-- Cell 14 at j = 1032: u = 11427 + 1032*32768 = 33828003, B = 19484929810, arrivals 185/128. -/
theorem cell14_arrivals :
    iter 185 19484929810 = 1 ∧ iter 128 175364368289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19484929810 ↔ P 175364368289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19484929810 ≠ iter k 175364368289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1032: u = 27811 + 1032*131072 = 135294115, B = 77929410322, arrivals 206/252. -/
theorem cell16_arrivals :
    iter 206 77929410322 = 1 ∧ iter 252 701364692897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77929410322 ↔ P 701364692897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 251, value 2. -/
theorem cell16_meet : iter 251 77929410322 = iter 251 701364692897 := by
  decide +kernel
/-- Cell 17 at j = 1032: u = 224419 + 1032*262144 = 270757027, B = 155956047634, arrivals 131/215. -/
theorem cell17_arrivals :
    iter 131 155956047634 = 1 ∧ iter 215 1403604428705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155956047634 ↔ P 1403604428705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 155956047634 = iter 214 1403604428705 := by
  decide +kernel
/-- Cell 18 at j = 1032: u = 93347 + 1032*524288 = 541158563, B = 311707332370, arrivals 208/170. -/
theorem cell18_arrivals :
    iter 208 311707332370 = 1 ∧ iter 170 2805365991329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311707332370 ↔ P 2805365991329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 311707332370 = iter 207 2805365991329 := by
  decide +kernel
/-- Cell 28 at j = 1032: u = 409824419 + 1032*452984832 = 467890171043, B = 269504738520850, arrivals 175/186. -/
theorem cell28_arrivals :
    iter 175 269504738520850 = 1 ∧ iter 186 2425542646687649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269504738520850 ↔ P 2425542646687649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 269504738520850 ≠ iter k 2425542646687649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1032: [1, 3, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2378386 ≠ iter k 21405473 ∧
    iter k 9517330 ≠ iter k 85655969 ∧
    iter k 19484929810 ≠ iter k 175364368289 ∧
    iter k 269504738520850 ≠ iter k 2425542646687649 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1032

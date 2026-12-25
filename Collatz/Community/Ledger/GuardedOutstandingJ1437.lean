set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1437.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1437, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1437 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1437.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1437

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










/-- Cell 0 at j = 1437: u = 0 + 1437*2 = 2874, B = 1655506, arrivals 62/135. -/
theorem cell0_arrivals :
    iter 62 1655506 = 1 ∧ iter 135 14899553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1655506 ↔ P 14899553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1655506 ≠ iter k 14899553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1437: u = 1 + 1437*4 = 5749, B = 3311506, arrivals 60/98. -/
theorem cell1_arrivals :
    iter 60 3311506 = 1 ∧ iter 98 29803553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3311506 ↔ P 29803553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 97, value 2. -/
theorem cell1_meet : iter 97 3311506 = iter 97 29803553 := by
  decide +kernel
/-- Cell 2 at j = 1437: u = 7 + 1437*8 = 11503, B = 6625810, arrivals 99/99. -/
theorem cell2_arrivals :
    iter 99 6625810 = 1 ∧ iter 99 59632289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6625810 ↔ P 59632289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 81, value 101. -/
theorem cell2_meet : iter 81 6625810 = iter 81 59632289 := by
  decide +kernel
/-- Cell 3 at j = 1437: u = 11 + 1437*16 = 23003, B = 13249810, arrivals 146/127. -/
theorem cell3_arrivals :
    iter 146 13249810 = 1 ∧ iter 127 119248289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13249810 ↔ P 119248289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13249810 ≠ iter k 119248289 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1437: u = 19 + 1437*32 = 46003, B = 26497810, arrivals 120/166. -/
theorem cell4_arrivals :
    iter 120 26497810 = 1 ∧ iter 166 238480289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26497810 ↔ P 238480289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 165, value 2. -/
theorem cell4_meet : iter 165 26497810 = iter 165 238480289 := by
  decide +kernel
/-- Cell 5 at j = 1437: u = 3 + 1437*64 = 91971, B = 52975378, arrivals 129/129. -/
theorem cell5_arrivals :
    iter 129 52975378 = 1 ∧ iter 129 476778401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52975378 ↔ P 476778401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 16127633. -/
theorem cell5_meet : iter 35 52975378 = iter 35 476778401 := by
  decide +kernel
/-- Cell 6 at j = 1437: u = 99 + 1437*128 = 184035, B = 106004242, arrivals 130/130. -/
theorem cell6_arrivals :
    iter 130 106004242 = 1 ∧ iter 130 954038177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106004242 ↔ P 954038177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 78, value 38378. -/
theorem cell6_meet : iter 78 106004242 = iter 78 954038177 := by
  decide +kernel
/-- Cell 7 at j = 1437: u = 35 + 1437*256 = 367907, B = 211914514, arrivals 188/131. -/
theorem cell7_arrivals :
    iter 188 211914514 = 1 ∧ iter 131 1907230625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211914514 ↔ P 1907230625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 211914514 ≠ iter k 1907230625 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1437: u = 419 + 1437*512 = 736163, B = 424029970, arrivals 208/208. -/
theorem cell8_arrivals :
    iter 208 424029970 = 1 ∧ iter 208 3816269729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424029970 ↔ P 3816269729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 1512776. -/
theorem cell8_meet : iter 43 424029970 = iter 43 3816269729 := by
  decide +kernel
/-- Cell 9 at j = 1437: u = 675 + 1437*1024 = 1472163, B = 847965970, arrivals 106/106. -/
theorem cell9_arrivals :
    iter 106 847965970 = 1 ∧ iter 106 7631693729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847965970 ↔ P 7631693729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 2832941. -/
theorem cell9_meet : iter 32 847965970 = iter 32 7631693729 := by
  decide +kernel
/-- Cell 10 at j = 1437: u = 163 + 1437*2048 = 2943139, B = 1695248146, arrivals 107/248. -/
theorem cell10_arrivals :
    iter 107 1695248146 = 1 ∧ iter 248 15257233313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1695248146 ↔ P 15257233313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1695248146 ≠ iter k 15257233313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1437: u = 1187 + 1437*4096 = 5887139, B = 3390992146, arrivals 387/211. -/
theorem cell11_arrivals :
    iter 387 3390992146 = 1 ∧ iter 211 30518929313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3390992146 ↔ P 30518929313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 386, value 2. -/
theorem cell11_meet : iter 386 3390992146 = iter 386 30518929313 := by
  decide +kernel
/-- Cell 12 at j = 1437: u = 7331 + 1437*8192 = 11779235, B = 6784839442, arrivals 109/155. -/
theorem cell12_arrivals :
    iter 109 6784839442 = 1 ∧ iter 155 61063554977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6784839442 ↔ P 61063554977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 154, value 2. -/
theorem cell12_meet : iter 154 6784839442 = iter 154 61063554977 := by
  decide +kernel
/-- Cell 13 at j = 1437: u = 3235 + 1437*16384 = 23547043, B = 13563096850, arrivals 297/110. -/
theorem cell13_arrivals :
    iter 297 13563096850 = 1 ∧ iter 110 122067871649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13563096850 ↔ P 122067871649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13563096850 ≠ iter k 122067871649 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1437: u = 11427 + 1437*32768 = 47099043, B = 27129048850, arrivals 214/111. -/
theorem cell14_arrivals :
    iter 214 27129048850 = 1 ∧ iter 111 244161439649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27129048850 ↔ P 244161439649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27129048850 ≠ iter k 244161439649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1437: u = 27811 + 1437*131072 = 188378275, B = 108505886482, arrivals 178/140. -/
theorem cell16_arrivals :
    iter 178 108505886482 = 1 ∧ iter 140 976552978337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108505886482 ↔ P 976552978337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 177, value 2. -/
theorem cell16_meet : iter 177 108505886482 = iter 177 976552978337 := by
  decide +kernel
/-- Cell 17 at j = 1437: u = 224419 + 1437*262144 = 376925347, B = 217108999954, arrivals 141/141. -/
theorem cell17_arrivals :
    iter 141 217108999954 = 1 ∧ iter 141 1953980999585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217108999954 ↔ P 1953980999585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 118, value 344. -/
theorem cell17_meet : iter 118 217108999954 = iter 118 1953980999585 := by
  decide +kernel
/-- Cell 18 at j = 1437: u = 93347 + 1437*524288 = 753495203, B = 434013237010, arrivals 226/264. -/
theorem cell18_arrivals :
    iter 226 434013237010 = 1 ∧ iter 264 3906119133089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434013237010 ↔ P 3906119133089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 263, value 2. -/
theorem cell18_meet : iter 263 434013237010 = iter 263 3906119133089 := by
  decide +kernel
/-- Cell 28 at j = 1437: u = 409824419 + 1437*452984832 = 651349028003, B = 375177040129810, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 375177040129810 = 1 ∧ iter 177 3376593361168289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375177040129810 ↔ P 3376593361168289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 2481477779. -/
theorem cell28_meet : iter 60 375177040129810 = iter 60 3376593361168289 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1437: [0, 3, 7, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1655506 ≠ iter k 14899553 ∧
    iter k 13249810 ≠ iter k 119248289 ∧
    iter k 211914514 ≠ iter k 1907230625 ∧
    iter k 1695248146 ≠ iter k 15257233313 ∧
    iter k 13563096850 ≠ iter k 122067871649 ∧
    iter k 27129048850 ≠ iter k 244161439649 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1437

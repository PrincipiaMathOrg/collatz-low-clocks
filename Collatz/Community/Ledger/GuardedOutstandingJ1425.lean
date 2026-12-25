set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1425.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1425, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1425 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1425.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1425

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










/-- Cell 0 at j = 1425: u = 0 + 1425*2 = 2850, B = 1641682, arrivals 108/154. -/
theorem cell0_arrivals :
    iter 108 1641682 = 1 ∧ iter 154 14775137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1641682 ↔ P 14775137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 1641682 = iter 153 14775137 := by
  decide +kernel
/-- Cell 1 at j = 1425: u = 1 + 1425*4 = 5701, B = 3283858, arrivals 109/128. -/
theorem cell1_arrivals :
    iter 109 3283858 = 1 ∧ iter 128 29554721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3283858 ↔ P 29554721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3283858 ≠ iter k 29554721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1425: u = 7 + 1425*8 = 11407, B = 6570514, arrivals 118/99. -/
theorem cell2_arrivals :
    iter 118 6570514 = 1 ∧ iter 99 59134625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6570514 ↔ P 59134625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6570514 ≠ iter k 59134625 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1425: u = 11 + 1425*16 = 22811, B = 13139218, arrivals 138/203. -/
theorem cell3_arrivals :
    iter 138 13139218 = 1 ∧ iter 203 118252961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13139218 ↔ P 118252961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13139218 ≠ iter k 118252961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1425: u = 19 + 1425*32 = 45619, B = 26276626, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 26276626 = 1 ∧ iter 112 236489633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26276626 ↔ P 236489633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 1664696. -/
theorem cell4_meet : iter 23 26276626 = iter 23 236489633 := by
  decide +kernel
/-- Cell 5 at j = 1425: u = 3 + 1425*64 = 91203, B = 52533010, arrivals 159/140. -/
theorem cell5_arrivals :
    iter 159 52533010 = 1 ∧ iter 140 472797089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52533010 ↔ P 472797089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 52533010 ≠ iter k 472797089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1425: u = 99 + 1425*128 = 182499, B = 105119506, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 105119506 = 1 ∧ iter 141 946075553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105119506 ↔ P 946075553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 8879474. -/
theorem cell6_meet : iter 21 105119506 = iter 21 946075553 := by
  decide +kernel
/-- Cell 7 at j = 1425: u = 35 + 1425*256 = 364835, B = 210145042, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 210145042 = 1 ∧ iter 134 1891305377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210145042 ↔ P 1891305377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 31557350. -/
theorem cell7_meet : iter 17 210145042 = iter 17 1891305377 := by
  decide +kernel
/-- Cell 8 at j = 1425: u = 419 + 1425*512 = 730019, B = 420491026, arrivals 208/78. -/
theorem cell8_arrivals :
    iter 208 420491026 = 1 ∧ iter 78 3784419233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420491026 ↔ P 3784419233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 207, value 2. -/
theorem cell8_meet : iter 207 420491026 = iter 207 3784419233 := by
  decide +kernel
/-- Cell 9 at j = 1425: u = 675 + 1425*1024 = 1459875, B = 840888082, arrivals 117/144. -/
theorem cell9_arrivals :
    iter 117 840888082 = 1 ∧ iter 144 7567992737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840888082 ↔ P 7567992737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 840888082 ≠ iter k 7567992737 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1425: u = 163 + 1425*2048 = 2918563, B = 1681092370, arrivals 145/164. -/
theorem cell10_arrivals :
    iter 145 1681092370 = 1 ∧ iter 164 15129831329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1681092370 ↔ P 15129831329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1681092370 ≠ iter k 15129831329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1425: u = 1187 + 1425*4096 = 5837987, B = 3362680594, arrivals 154/154. -/
theorem cell11_arrivals :
    iter 154 3362680594 = 1 ∧ iter 154 30264125345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3362680594 ↔ P 30264125345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 134811155. -/
theorem cell11_meet : iter 30 3362680594 = iter 30 30264125345 := by
  decide +kernel
/-- Cell 12 at j = 1425: u = 7331 + 1425*8192 = 11680931, B = 6728216338, arrivals 139/139. -/
theorem cell12_arrivals :
    iter 139 6728216338 = 1 ∧ iter 139 60553947041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6728216338 ↔ P 60553947041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 100, value 425. -/
theorem cell12_meet : iter 100 6728216338 = iter 100 60553947041 := by
  decide +kernel
/-- Cell 13 at j = 1425: u = 3235 + 1425*16384 = 23350435, B = 13449850642, arrivals 140/175. -/
theorem cell13_arrivals :
    iter 140 13449850642 = 1 ∧ iter 175 121048655777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13449850642 ↔ P 121048655777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13449850642 ≠ iter k 121048655777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1425: u = 11427 + 1425*32768 = 46705827, B = 26902556434, arrivals 149/233. -/
theorem cell14_arrivals :
    iter 149 26902556434 = 1 ∧ iter 233 242123007905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26902556434 ↔ P 242123007905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 26902556434 = iter 232 242123007905 := by
  decide +kernel
/-- Cell 16 at j = 1425: u = 27811 + 1425*131072 = 186805411, B = 107599916818, arrivals 216/178. -/
theorem cell16_arrivals :
    iter 216 107599916818 = 1 ∧ iter 178 968399251361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107599916818 ↔ P 968399251361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 215, value 2. -/
theorem cell16_meet : iter 215 107599916818 = iter 215 968399251361 := by
  decide +kernel
/-- Cell 17 at j = 1425: u = 224419 + 1425*262144 = 373779619, B = 215297060626, arrivals 217/198. -/
theorem cell17_arrivals :
    iter 217 215297060626 = 1 ∧ iter 198 1937673545633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215297060626 ↔ P 1937673545633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 215297060626 ≠ iter k 1937673545633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1425: u = 93347 + 1425*524288 = 747203747, B = 430389358354, arrivals 153/237. -/
theorem cell18_arrivals :
    iter 153 430389358354 = 1 ∧ iter 237 3873504225185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430389358354 ↔ P 3873504225185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 236, value 2. -/
theorem cell18_meet : iter 236 430389358354 = iter 236 3873504225185 := by
  decide +kernel
/-- Cell 28 at j = 1425: u = 409824419 + 1425*452984832 = 645913210019, B = 372046008971026, arrivals 345/345. -/
theorem cell28_arrivals :
    iter 345 372046008971026 = 1 ∧ iter 345 3348414080739233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372046008971026 ↔ P 3348414080739233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 98319728792. -/
theorem cell28_meet : iter 42 372046008971026 = iter 42 3348414080739233 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1425: [1, 2, 3, 5, 9, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3283858 ≠ iter k 29554721 ∧
    iter k 6570514 ≠ iter k 59134625 ∧
    iter k 13139218 ≠ iter k 118252961 ∧
    iter k 52533010 ≠ iter k 472797089 ∧
    iter k 840888082 ≠ iter k 7567992737 ∧
    iter k 1681092370 ≠ iter k 15129831329 ∧
    iter k 13449850642 ≠ iter k 121048655777 ∧
    iter k 215297060626 ≠ iter k 1937673545633 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1425

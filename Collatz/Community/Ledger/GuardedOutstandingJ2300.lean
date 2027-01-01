set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2300.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2300, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2300 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2300.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2300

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










/-- Cell 0 at j = 2300: u = 0 + 2300*2 = 4600, B = 2649682, arrivals 96/169. -/
theorem cell0_arrivals :
    iter 96 2649682 = 1 ∧ iter 169 23847137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2649682 ↔ P 23847137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2649682 ≠ iter k 23847137 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2300: u = 1 + 2300*4 = 9201, B = 5299858, arrivals 86/151. -/
theorem cell1_arrivals :
    iter 86 5299858 = 1 ∧ iter 151 47698721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5299858 ↔ P 47698721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5299858 ≠ iter k 47698721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2300: u = 7 + 2300*8 = 18407, B = 10602514, arrivals 87/144. -/
theorem cell2_arrivals :
    iter 87 10602514 = 1 ∧ iter 144 95422625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10602514 ↔ P 95422625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10602514 ≠ iter k 95422625 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2300: u = 11 + 2300*16 = 36811, B = 21203218, arrivals 153/164. -/
theorem cell3_arrivals :
    iter 153 21203218 = 1 ∧ iter 164 190828961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21203218 ↔ P 190828961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21203218 ≠ iter k 190828961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2300: u = 19 + 2300*32 = 73619, B = 42404626, arrivals 89/146. -/
theorem cell4_arrivals :
    iter 89 42404626 = 1 ∧ iter 146 381641633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42404626 ↔ P 381641633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42404626 ≠ iter k 381641633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2300: u = 3 + 2300*64 = 147203, B = 84789010, arrivals 166/71. -/
theorem cell5_arrivals :
    iter 166 84789010 = 1 ∧ iter 71 763101089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84789010 ↔ P 763101089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84789010 ≠ iter k 763101089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2300: u = 99 + 2300*128 = 294499, B = 169631506, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 169631506 = 1 ∧ iter 118 1526683553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169631506 ↔ P 1526683553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 5373308. -/
theorem cell6_meet : iter 24 169631506 = iter 24 1526683553 := by
  decide +kernel
/-- Cell 7 at j = 2300: u = 35 + 2300*256 = 588835, B = 339169042, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 339169042 = 1 ∧ iter 157 3052521377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339169042 ↔ P 3052521377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33955202. -/
theorem cell7_meet : iter 16 339169042 = iter 16 3052521377 := by
  decide +kernel
/-- Cell 8 at j = 2300: u = 419 + 2300*512 = 1178019, B = 678539026, arrivals 93/120. -/
theorem cell8_arrivals :
    iter 93 678539026 = 1 ∧ iter 120 6106851233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678539026 ↔ P 6106851233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 678539026 ≠ iter k 6106851233 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2300: u = 675 + 2300*1024 = 2355875, B = 1356984082, arrivals 151/170. -/
theorem cell9_arrivals :
    iter 151 1356984082 = 1 ∧ iter 170 12212856737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1356984082 ↔ P 12212856737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1356984082 ≠ iter k 12212856737 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2300: u = 163 + 2300*2048 = 4710563, B = 2713284370, arrivals 95/206. -/
theorem cell10_arrivals :
    iter 95 2713284370 = 1 ∧ iter 206 24419559329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2713284370 ↔ P 24419559329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2713284370 ≠ iter k 24419559329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2300: u = 1187 + 2300*4096 = 9421987, B = 5427064594, arrivals 161/99. -/
theorem cell11_arrivals :
    iter 161 5427064594 = 1 ∧ iter 99 48843581345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5427064594 ↔ P 48843581345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 5427064594 = iter 160 48843581345 := by
  decide +kernel
/-- Cell 12 at j = 2300: u = 7331 + 2300*8192 = 18848931, B = 10856984338, arrivals 97/162. -/
theorem cell12_arrivals :
    iter 97 10856984338 = 1 ∧ iter 162 97712859041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10856984338 ↔ P 97712859041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10856984338 ≠ iter k 97712859041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2300: u = 3235 + 2300*16384 = 37686435, B = 21707386642, arrivals 182/163. -/
theorem cell13_arrivals :
    iter 182 21707386642 = 1 ∧ iter 163 195366479777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21707386642 ↔ P 195366479777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21707386642 ≠ iter k 195366479777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2300: u = 11427 + 2300*32768 = 75377827, B = 43417628434, arrivals 267/137. -/
theorem cell14_arrivals :
    iter 267 43417628434 = 1 ∧ iter 137 390758655905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43417628434 ↔ P 390758655905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 266, value 2. -/
theorem cell14_meet : iter 266 43417628434 = iter 266 390758655905 := by
  decide +kernel
/-- Cell 16 at j = 2300: u = 27811 + 2300*131072 = 301493411, B = 173660204818, arrivals 215/215. -/
theorem cell16_arrivals :
    iter 215 173660204818 = 1 ∧ iter 215 1562941843361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173660204818 ↔ P 1562941843361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 580175345. -/
theorem cell16_meet : iter 32 173660204818 = iter 32 1562941843361 := by
  decide +kernel
/-- Cell 17 at j = 2300: u = 224419 + 2300*262144 = 603155619, B = 347417636626, arrivals 140/129. -/
theorem cell17_arrivals :
    iter 140 347417636626 = 1 ∧ iter 129 3126758729633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347417636626 ↔ P 3126758729633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 347417636626 ≠ iter k 3126758729633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2300: u = 93347 + 2300*524288 = 1205955747, B = 694630510354, arrivals 206/244. -/
theorem cell18_arrivals :
    iter 206 694630510354 = 1 ∧ iter 244 6251674593185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694630510354 ↔ P 6251674593185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 694630510354 = iter 243 6251674593185 := by
  decide +kernel
/-- Cell 28 at j = 2300: u = 409824419 + 2300*452984832 = 1042274938019, B = 600350364299026, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 600350364299026 = 1 ∧ iter 222 5403153278691233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600350364299026 ↔ P 5403153278691233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 211537582535. -/
theorem cell28_meet : iter 40 600350364299026 = iter 40 5403153278691233 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 2300: [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2649682 ≠ iter k 23847137 ∧
    iter k 5299858 ≠ iter k 47698721 ∧
    iter k 10602514 ≠ iter k 95422625 ∧
    iter k 21203218 ≠ iter k 190828961 ∧
    iter k 42404626 ≠ iter k 381641633 ∧
    iter k 84789010 ≠ iter k 763101089 ∧
    iter k 678539026 ≠ iter k 6106851233 ∧
    iter k 1356984082 ≠ iter k 12212856737 ∧
    iter k 2713284370 ≠ iter k 24419559329 ∧
    iter k 10856984338 ≠ iter k 97712859041 ∧
    iter k 21707386642 ≠ iter k 195366479777 ∧
    iter k 347417636626 ≠ iter k 3126758729633 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2300

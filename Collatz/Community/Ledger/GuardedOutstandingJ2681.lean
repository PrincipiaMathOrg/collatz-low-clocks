set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2681.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2681, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2681 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2681.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2681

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










/-- Cell 0 at j = 2681: u = 0 + 2681*2 = 5362, B = 3088594, arrivals 128/128. -/
theorem cell0_arrivals :
    iter 128 3088594 = 1 ∧ iter 128 27797345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3088594 ↔ P 27797345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 13061. -/
theorem cell0_meet : iter 38 3088594 = iter 38 27797345 := by
  decide +kernel
/-- Cell 1 at j = 2681: u = 1 + 2681*4 = 10725, B = 6177682, arrivals 140/167. -/
theorem cell1_arrivals :
    iter 140 6177682 = 1 ∧ iter 167 55599137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6177682 ↔ P 55599137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6177682 ≠ iter k 55599137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2681: u = 7 + 2681*8 = 21455, B = 12358162, arrivals 111/214. -/
theorem cell2_arrivals :
    iter 111 12358162 = 1 ∧ iter 214 111223457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12358162 ↔ P 111223457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12358162 ≠ iter k 111223457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2681: u = 11 + 2681*16 = 42907, B = 24714514, arrivals 139/169. -/
theorem cell3_arrivals :
    iter 139 24714514 = 1 ∧ iter 169 222430625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24714514 ↔ P 222430625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 24714514 = iter 168 222430625 := by
  decide +kernel
/-- Cell 4 at j = 2681: u = 19 + 2681*32 = 85811, B = 49427218, arrivals 140/216. -/
theorem cell4_arrivals :
    iter 140 49427218 = 1 ∧ iter 216 444844961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49427218 ↔ P 444844961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 215, value 2. -/
theorem cell4_meet : iter 215 49427218 = iter 215 444844961 := by
  decide +kernel
/-- Cell 5 at j = 2681: u = 3 + 2681*64 = 171587, B = 98834194, arrivals 171/106. -/
theorem cell5_arrivals :
    iter 171 98834194 = 1 ∧ iter 106 889507745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98834194 ↔ P 889507745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 98834194 ≠ iter k 889507745 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2681: u = 99 + 2681*128 = 343267, B = 197721874, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 197721874 = 1 ∧ iter 161 1779496865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197721874 ↔ P 1779496865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 22268828. -/
theorem cell6_meet : iter 19 197721874 = iter 19 1779496865 := by
  decide +kernel
/-- Cell 7 at j = 2681: u = 35 + 2681*256 = 686371, B = 395349778, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 395349778 = 1 ∧ iter 173 3558148001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395349778 ↔ P 3558148001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 59369429. -/
theorem cell7_meet : iter 17 395349778 = iter 17 3558148001 := by
  decide +kernel
/-- Cell 8 at j = 2681: u = 419 + 2681*512 = 1373091, B = 790900498, arrivals 136/220. -/
theorem cell8_arrivals :
    iter 136 790900498 = 1 ∧ iter 220 7118104481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790900498 ↔ P 7118104481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 219, value 2. -/
theorem cell8_meet : iter 219 790900498 = iter 219 7118104481 := by
  decide +kernel
/-- Cell 9 at j = 2681: u = 675 + 2681*1024 = 2746019, B = 1581707026, arrivals 118/202. -/
theorem cell9_arrivals :
    iter 118 1581707026 = 1 ∧ iter 202 14235363233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1581707026 ↔ P 14235363233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 201, value 2. -/
theorem cell9_meet : iter 201 1581707026 = iter 201 14235363233 := by
  decide +kernel
/-- Cell 10 at j = 2681: u = 163 + 2681*2048 = 5490851, B = 3162730258, arrivals 176/230. -/
theorem cell10_arrivals :
    iter 176 3162730258 = 1 ∧ iter 230 28464572321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3162730258 ↔ P 28464572321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 229, value 2. -/
theorem cell10_meet : iter 229 3162730258 = iter 229 28464572321 := by
  decide +kernel
/-- Cell 11 at j = 2681: u = 1187 + 2681*4096 = 10982563, B = 6325956370, arrivals 150/150. -/
theorem cell11_arrivals :
    iter 150 6325956370 = 1 ∧ iter 150 56933607329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6325956370 ↔ P 56933607329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 100191611. -/
theorem cell11_meet : iter 25 6325956370 = iter 25 56933607329 := by
  decide +kernel
/-- Cell 12 at j = 2681: u = 7331 + 2681*8192 = 21970083, B = 12654767890, arrivals 148/186. -/
theorem cell12_arrivals :
    iter 148 12654767890 = 1 ∧ iter 186 113892911009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12654767890 ↔ P 113892911009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 12654767890 = iter 185 113892911009 := by
  decide +kernel
/-- Cell 13 at j = 2681: u = 3235 + 2681*16384 = 43928739, B = 25302953746, arrivals 114/225. -/
theorem cell13_arrivals :
    iter 114 25302953746 = 1 ∧ iter 225 227726583713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25302953746 ↔ P 227726583713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25302953746 ≠ iter k 227726583713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2681: u = 11427 + 2681*32768 = 87862435, B = 50608762642, arrivals 169/440. -/
theorem cell14_arrivals :
    iter 169 50608762642 = 1 ∧ iter 440 455478863777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50608762642 ↔ P 455478863777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50608762642 ≠ iter k 455478863777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2681: u = 27811 + 2681*131072 = 351431843, B = 202424741650, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 202424741650 = 1 ∧ iter 163 1821822674849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202424741650 ↔ P 1821822674849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 150283064. -/
theorem cell16_meet : iter 31 202424741650 = iter 31 1821822674849 := by
  decide +kernel
/-- Cell 17 at j = 2681: u = 224419 + 2681*262144 = 703032483, B = 404946710290, arrivals 183/256. -/
theorem cell17_arrivals :
    iter 183 404946710290 = 1 ∧ iter 256 3644520392609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404946710290 ↔ P 3644520392609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 404946710290 ≠ iter k 3644520392609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2681: u = 93347 + 2681*524288 = 1405709475, B = 809688657682, arrivals 165/295. -/
theorem cell18_arrivals :
    iter 165 809688657682 = 1 ∧ iter 295 7287197919137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809688657682 ↔ P 7287197919137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 294, value 2. -/
theorem cell18_meet : iter 294 809688657682 = iter 294 7287197919137 := by
  decide +kernel
/-- Cell 28 at j = 2681: u = 409824419 + 2681*452984832 = 1214862159011, B = 699760603590418, arrivals 235/254. -/
theorem cell28_arrivals :
    iter 235 699760603590418 = 1 ∧ iter 254 6297845432313761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699760603590418 ↔ P 6297845432313761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 699760603590418 ≠ iter k 6297845432313761 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2681: [1, 2, 5, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6177682 ≠ iter k 55599137 ∧
    iter k 12358162 ≠ iter k 111223457 ∧
    iter k 98834194 ≠ iter k 889507745 ∧
    iter k 25302953746 ≠ iter k 227726583713 ∧
    iter k 50608762642 ≠ iter k 455478863777 ∧
    iter k 404946710290 ≠ iter k 3644520392609 ∧
    iter k 699760603590418 ≠ iter k 6297845432313761 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2681

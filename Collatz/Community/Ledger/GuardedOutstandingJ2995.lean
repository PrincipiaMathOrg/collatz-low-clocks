set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2995.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2995, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2995 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2995.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2995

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










/-- Cell 0 at j = 2995: u = 0 + 2995*2 = 5990, B = 3450322, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3450322 = 1 ∧ iter 87 31052897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3450322 ↔ P 31052897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 51, value 35054. -/
theorem cell0_meet : iter 51 3450322 = iter 51 31052897 := by
  decide +kernel
/-- Cell 1 at j = 2995: u = 1 + 2995*4 = 11981, B = 6901138, arrivals 61/191. -/
theorem cell1_arrivals :
    iter 61 6901138 = 1 ∧ iter 191 62110241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6901138 ↔ P 62110241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 190, value 2. -/
theorem cell1_meet : iter 190 6901138 = iter 190 62110241 := by
  decide +kernel
/-- Cell 2 at j = 2995: u = 7 + 2995*8 = 23967, B = 13805074, arrivals 100/122. -/
theorem cell2_arrivals :
    iter 100 13805074 = 1 ∧ iter 122 124245665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13805074 ↔ P 124245665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 13805074 = iter 121 124245665 := by
  decide +kernel
/-- Cell 3 at j = 2995: u = 11 + 2995*16 = 47931, B = 27608338, arrivals 250/193. -/
theorem cell3_arrivals :
    iter 250 27608338 = 1 ∧ iter 193 248475041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27608338 ↔ P 248475041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27608338 ≠ iter k 248475041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2995: u = 19 + 2995*32 = 95859, B = 55214866, arrivals 205/205. -/
theorem cell4_arrivals :
    iter 205 55214866 = 1 ∧ iter 205 496933793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55214866 ↔ P 496933793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 4427171. -/
theorem cell4_meet : iter 29 55214866 = iter 29 496933793 := by
  decide +kernel
/-- Cell 5 at j = 2995: u = 3 + 2995*64 = 191683, B = 110409490, arrivals 252/252. -/
theorem cell5_arrivals :
    iter 252 110409490 = 1 ∧ iter 252 993685409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110409490 ↔ P 993685409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 77, value 2158508. -/
theorem cell5_meet : iter 77 110409490 = iter 77 993685409 := by
  decide +kernel
/-- Cell 6 at j = 2995: u = 99 + 2995*128 = 383459, B = 220872466, arrivals 112/123. -/
theorem cell6_arrivals :
    iter 112 220872466 = 1 ∧ iter 123 1987852193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220872466 ↔ P 1987852193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 220872466 ≠ iter k 1987852193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2995: u = 35 + 2995*256 = 766755, B = 441650962, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 441650962 = 1 ∧ iter 94 3974858657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441650962 ↔ P 3974858657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 149225510. -/
theorem cell7_meet : iter 19 441650962 = iter 19 3974858657 := by
  decide +kernel
/-- Cell 8 at j = 2995: u = 419 + 2995*512 = 1533859, B = 883502866, arrivals 79/128. -/
theorem cell8_arrivals :
    iter 79 883502866 = 1 ∧ iter 128 7951525793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883502866 ↔ P 7951525793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 883502866 ≠ iter k 7951525793 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2995: u = 675 + 2995*1024 = 3067555, B = 1766911762, arrivals 134/145. -/
theorem cell9_arrivals :
    iter 134 1766911762 = 1 ∧ iter 145 15902205857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1766911762 ↔ P 15902205857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1766911762 ≠ iter k 15902205857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2995: u = 163 + 2995*2048 = 6133923, B = 3533139730, arrivals 108/70. -/
theorem cell10_arrivals :
    iter 108 3533139730 = 1 ∧ iter 70 31798257569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3533139730 ↔ P 31798257569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 107, value 2. -/
theorem cell10_meet : iter 107 3533139730 = iter 107 31798257569 := by
  decide +kernel
/-- Cell 11 at j = 2995: u = 1187 + 2995*4096 = 12268707, B = 7066775314, arrivals 98/201. -/
theorem cell11_arrivals :
    iter 98 7066775314 = 1 ∧ iter 201 63600977825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7066775314 ↔ P 63600977825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7066775314 ≠ iter k 63600977825 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2995: u = 7331 + 2995*8192 = 24542371, B = 14136405778, arrivals 129/221. -/
theorem cell12_arrivals :
    iter 129 14136405778 = 1 ∧ iter 221 127227652001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14136405778 ↔ P 127227652001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 14136405778 = iter 220 127227652001 := by
  decide +kernel
/-- Cell 13 at j = 2995: u = 3235 + 2995*16384 = 49073315, B = 28266229522, arrivals 157/138. -/
theorem cell13_arrivals :
    iter 157 28266229522 = 1 ∧ iter 138 254396065697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28266229522 ↔ P 254396065697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28266229522 ≠ iter k 254396065697 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2995: u = 11427 + 2995*32768 = 98151587, B = 56535314194, arrivals 134/139. -/
theorem cell14_arrivals :
    iter 134 56535314194 = 1 ∧ iter 139 508817827745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56535314194 ↔ P 508817827745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56535314194 ≠ iter k 508817827745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2995: u = 27811 + 2995*131072 = 392588451, B = 226130947858, arrivals 168/225. -/
theorem cell16_arrivals :
    iter 168 226130947858 = 1 ∧ iter 225 2035178530721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226130947858 ↔ P 2035178530721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 226130947858 ≠ iter k 2035178530721 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2995: u = 224419 + 2995*262144 = 785345699, B = 452359122706, arrivals 237/245. -/
theorem cell17_arrivals :
    iter 237 452359122706 = 1 ∧ iter 245 4071232104353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452359122706 ↔ P 4071232104353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 244, value 2. -/
theorem cell17_meet : iter 244 452359122706 = iter 244 4071232104353 := by
  decide +kernel
/-- Cell 18 at j = 2995: u = 93347 + 2995*524288 = 1570335907, B = 904513482514, arrivals 116/227. -/
theorem cell18_arrivals :
    iter 116 904513482514 = 1 ∧ iter 227 8140621342625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904513482514 ↔ P 8140621342625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 904513482514 ≠ iter k 8140621342625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2995: u = 409824419 + 2995*452984832 = 1357099396259, B = 781689252245266, arrivals 232/159. -/
theorem cell28_arrivals :
    iter 232 781689252245266 = 1 ∧ iter 159 7035203270207393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781689252245266 ↔ P 7035203270207393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 781689252245266 ≠ iter k 7035203270207393 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2995: [3, 6, 8, 9, 11, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27608338 ≠ iter k 248475041 ∧
    iter k 220872466 ≠ iter k 1987852193 ∧
    iter k 883502866 ≠ iter k 7951525793 ∧
    iter k 1766911762 ≠ iter k 15902205857 ∧
    iter k 7066775314 ≠ iter k 63600977825 ∧
    iter k 28266229522 ≠ iter k 254396065697 ∧
    iter k 56535314194 ≠ iter k 508817827745 ∧
    iter k 226130947858 ≠ iter k 2035178530721 ∧
    iter k 904513482514 ≠ iter k 8140621342625 ∧
    iter k 781689252245266 ≠ iter k 7035203270207393 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2995

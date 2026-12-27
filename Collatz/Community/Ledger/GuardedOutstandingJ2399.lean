set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2399.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2399, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2399 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2399.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2399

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










/-- Cell 0 at j = 2399: u = 0 + 2399*2 = 4798, B = 2763730, arrivals 107/169. -/
theorem cell0_arrivals :
    iter 107 2763730 = 1 ∧ iter 169 24873569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2763730 ↔ P 24873569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2763730 = iter 168 24873569 := by
  decide +kernel
/-- Cell 1 at j = 2399: u = 1 + 2399*4 = 9597, B = 5527954, arrivals 59/86. -/
theorem cell1_arrivals :
    iter 59 5527954 = 1 ∧ iter 86 49751585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5527954 ↔ P 49751585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5527954 ≠ iter k 49751585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2399: u = 7 + 2399*8 = 19199, B = 11058706, arrivals 125/109. -/
theorem cell2_arrivals :
    iter 125 11058706 = 1 ∧ iter 109 99528353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11058706 ↔ P 99528353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 11058706 = iter 124 99528353 := by
  decide +kernel
/-- Cell 3 at j = 2399: u = 11 + 2399*16 = 38395, B = 22115602, arrivals 61/180. -/
theorem cell3_arrivals :
    iter 61 22115602 = 1 ∧ iter 180 199040417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22115602 ↔ P 199040417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22115602 ≠ iter k 199040417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2399: u = 19 + 2399*32 = 76787, B = 44229394, arrivals 135/89. -/
theorem cell4_arrivals :
    iter 135 44229394 = 1 ∧ iter 89 398064545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44229394 ↔ P 398064545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 134, value 2. -/
theorem cell4_meet : iter 134 44229394 = iter 134 398064545 := by
  decide +kernel
/-- Cell 5 at j = 2399: u = 3 + 2399*64 = 153539, B = 88438546, arrivals 112/201. -/
theorem cell5_arrivals :
    iter 112 88438546 = 1 ∧ iter 201 795946913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88438546 ↔ P 795946913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 88438546 ≠ iter k 795946913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2399: u = 99 + 2399*128 = 307171, B = 176930578, arrivals 194/91. -/
theorem cell6_arrivals :
    iter 194 176930578 = 1 ∧ iter 91 1592375201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176930578 ↔ P 1592375201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 176930578 ≠ iter k 1592375201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2399: u = 35 + 2399*256 = 614179, B = 353767186, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 353767186 = 1 ∧ iter 92 3183904673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353767186 ↔ P 3183904673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 79687496. -/
theorem cell7_meet : iter 18 353767186 = iter 18 3183904673 := by
  decide +kernel
/-- Cell 8 at j = 2399: u = 419 + 2399*512 = 1228707, B = 707735314, arrivals 115/223. -/
theorem cell8_arrivals :
    iter 115 707735314 = 1 ∧ iter 223 6369617825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707735314 ↔ P 6369617825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 222, value 2. -/
theorem cell8_meet : iter 222 707735314 = iter 222 6369617825 := by
  decide +kernel
/-- Cell 9 at j = 2399: u = 675 + 2399*1024 = 2457251, B = 1415376658, arrivals 186/94. -/
theorem cell9_arrivals :
    iter 186 1415376658 = 1 ∧ iter 94 12738389921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1415376658 ↔ P 12738389921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 185, value 2. -/
theorem cell9_meet : iter 185 1415376658 = iter 185 12738389921 := by
  decide +kernel
/-- Cell 10 at j = 2399: u = 163 + 2399*2048 = 4913315, B = 2830069522, arrivals 103/206. -/
theorem cell10_arrivals :
    iter 103 2830069522 = 1 ∧ iter 206 25470625697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2830069522 ↔ P 25470625697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2830069522 ≠ iter k 25470625697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2399: u = 1187 + 2399*4096 = 9827491, B = 5660634898, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 5660634898 = 1 ∧ iter 118 50945714081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5660634898 ↔ P 50945714081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 10097480. -/
theorem cell11_meet : iter 44 5660634898 = iter 44 50945714081 := by
  decide +kernel
/-- Cell 12 at j = 2399: u = 7331 + 2399*8192 = 19659939, B = 11324124946, arrivals 105/203. -/
theorem cell12_arrivals :
    iter 105 11324124946 = 1 ∧ iter 203 101917124513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11324124946 ↔ P 101917124513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 202, value 2. -/
theorem cell12_meet : iter 202 11324124946 = iter 202 101917124513 := by
  decide +kernel
/-- Cell 13 at j = 2399: u = 3235 + 2399*16384 = 39308451, B = 22641667858, arrivals 136/136. -/
theorem cell13_arrivals :
    iter 136 22641667858 = 1 ∧ iter 136 203775010721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22641667858 ↔ P 203775010721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 130, value 20. -/
theorem cell13_meet : iter 130 22641667858 = iter 130 203775010721 := by
  decide +kernel
/-- Cell 14 at j = 2399: u = 11427 + 2399*32768 = 78621859, B = 45286190866, arrivals 137/99. -/
theorem cell14_arrivals :
    iter 137 45286190866 = 1 ∧ iter 99 407575717793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45286190866 ↔ P 407575717793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 136, value 2. -/
theorem cell14_meet : iter 136 45286190866 = iter 136 407575717793 := by
  decide +kernel
/-- Cell 16 at j = 2399: u = 27811 + 2399*131072 = 314469539, B = 181134454546, arrivals 101/193. -/
theorem cell16_arrivals :
    iter 101 181134454546 = 1 ∧ iter 193 1630210090913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181134454546 ↔ P 1630210090913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 192, value 2. -/
theorem cell16_meet : iter 192 181134454546 = iter 192 1630210090913 := by
  decide +kernel
/-- Cell 17 at j = 2399: u = 224419 + 2399*262144 = 629107875, B = 362366136082, arrivals 232/213. -/
theorem cell17_arrivals :
    iter 232 362366136082 = 1 ∧ iter 213 3261295224737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362366136082 ↔ P 3261295224737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 362366136082 ≠ iter k 3261295224737 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2399: u = 93347 + 2399*524288 = 1257860259, B = 724527509266, arrivals 125/141. -/
theorem cell18_arrivals :
    iter 125 724527509266 = 1 ∧ iter 141 6520747583393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724527509266 ↔ P 6520747583393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 140, value 2. -/
theorem cell18_meet : iter 140 724527509266 = iter 140 6520747583393 := by
  decide +kernel
/-- Cell 28 at j = 2399: u = 409824419 + 2399*452984832 = 1087120436387, B = 626181371358994, arrivals 230/303. -/
theorem cell28_arrivals :
    iter 230 626181371358994 = 1 ∧ iter 303 5635632342230945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626181371358994 ↔ P 5635632342230945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 626181371358994 ≠ iter k 5635632342230945 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2399: [1, 3, 5, 6, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5527954 ≠ iter k 49751585 ∧
    iter k 22115602 ≠ iter k 199040417 ∧
    iter k 88438546 ≠ iter k 795946913 ∧
    iter k 176930578 ≠ iter k 1592375201 ∧
    iter k 2830069522 ≠ iter k 25470625697 ∧
    iter k 362366136082 ≠ iter k 3261295224737 ∧
    iter k 626181371358994 ≠ iter k 5635632342230945 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2399

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3828.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3828, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3828 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3828.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3828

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










/-- Cell 0 at j = 3828: u = 0 + 3828*2 = 7656, B = 4409938, arrivals 81/138. -/
theorem cell0_arrivals :
    iter 81 4409938 = 1 ∧ iter 138 39689441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4409938 ↔ P 39689441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4409938 ≠ iter k 39689441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3828: u = 1 + 3828*4 = 15313, B = 8820370, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 8820370 = 1 ∧ iter 112 79383329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8820370 ↔ P 79383329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 18650. -/
theorem cell1_meet : iter 39 8820370 = iter 39 79383329 := by
  decide +kernel
/-- Cell 2 at j = 3828: u = 7 + 3828*8 = 30631, B = 17643538, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 17643538 = 1 ∧ iter 113 158791841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17643538 ↔ P 158791841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 33, value 88418. -/
theorem cell2_meet : iter 33 17643538 = iter 33 158791841 := by
  decide +kernel
/-- Cell 3 at j = 3828: u = 11 + 3828*16 = 61259, B = 35285266, arrivals 152/103. -/
theorem cell3_arrivals :
    iter 152 35285266 = 1 ∧ iter 103 317567393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35285266 ↔ P 317567393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35285266 ≠ iter k 317567393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3828: u = 19 + 3828*32 = 122515, B = 70568722, arrivals 115/123. -/
theorem cell4_arrivals :
    iter 115 70568722 = 1 ∧ iter 123 635118497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70568722 ↔ P 635118497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 70568722 = iter 122 635118497 := by
  decide +kernel
/-- Cell 5 at j = 3828: u = 3 + 3828*64 = 244995, B = 141117202, arrivals 143/108. -/
theorem cell5_arrivals :
    iter 143 141117202 = 1 ∧ iter 108 1270054817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141117202 ↔ P 1270054817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 141117202 ≠ iter k 1270054817 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3828: u = 99 + 3828*128 = 490083, B = 282287890, arrivals 163/182. -/
theorem cell6_arrivals :
    iter 163 282287890 = 1 ∧ iter 182 2540591009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282287890 ↔ P 2540591009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 282287890 ≠ iter k 2540591009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3828: u = 35 + 3828*256 = 980003, B = 564481810, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 564481810 = 1 ∧ iter 145 5080336289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564481810 ↔ P 5080336289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56511920. -/
theorem cell7_meet : iter 16 564481810 = iter 16 5080336289 := by
  decide +kernel
/-- Cell 8 at j = 3828: u = 419 + 3828*512 = 1960355, B = 1129164562, arrivals 165/192. -/
theorem cell8_arrivals :
    iter 165 1129164562 = 1 ∧ iter 192 10162481057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1129164562 ↔ P 10162481057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1129164562 ≠ iter k 10162481057 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3828: u = 675 + 3828*1024 = 3920547, B = 2258235154, arrivals 120/112. -/
theorem cell9_arrivals :
    iter 120 2258235154 = 1 ∧ iter 112 20324116385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2258235154 ↔ P 20324116385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 119, value 2. -/
theorem cell9_meet : iter 119 2258235154 = iter 119 20324116385 := by
  decide +kernel
/-- Cell 10 at j = 3828: u = 163 + 3828*2048 = 7839907, B = 4515786514, arrivals 148/186. -/
theorem cell10_arrivals :
    iter 148 4515786514 = 1 ∧ iter 186 40642078625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4515786514 ↔ P 40642078625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4515786514 = iter 185 40642078625 := by
  decide +kernel
/-- Cell 11 at j = 3828: u = 1187 + 3828*4096 = 15680675, B = 9032068882, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 9032068882 = 1 ∧ iter 111 81288619937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9032068882 ↔ P 81288619937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 95367665. -/
theorem cell11_meet : iter 24 9032068882 = iter 24 81288619937 := by
  decide +kernel
/-- Cell 12 at j = 3828: u = 7331 + 3828*8192 = 31366307, B = 18066992914, arrivals 123/188. -/
theorem cell12_arrivals :
    iter 123 18066992914 = 1 ∧ iter 188 162602936225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18066992914 ↔ P 162602936225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18066992914 ≠ iter k 162602936225 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3828: u = 3235 + 3828*16384 = 62721187, B = 36127403794, arrivals 178/170. -/
theorem cell13_arrivals :
    iter 178 36127403794 = 1 ∧ iter 170 325146634145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36127403794 ↔ P 325146634145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 36127403794 = iter 177 325146634145 := by
  decide +kernel
/-- Cell 14 at j = 3828: u = 11427 + 3828*32768 = 125447331, B = 72257662738, arrivals 171/144. -/
theorem cell14_arrivals :
    iter 171 72257662738 = 1 ∧ iter 144 650318964641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72257662738 ↔ P 650318964641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72257662738 ≠ iter k 650318964641 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3828: u = 27811 + 3828*131072 = 501771427, B = 289020342034, arrivals 119/303. -/
theorem cell16_arrivals :
    iter 119 289020342034 = 1 ∧ iter 303 2601183078305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289020342034 ↔ P 2601183078305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 302, value 2. -/
theorem cell16_meet : iter 302 289020342034 = iter 302 2601183078305 := by
  decide +kernel
/-- Cell 17 at j = 3828: u = 224419 + 3828*262144 = 1003711651, B = 578137911058, arrivals 117/193. -/
theorem cell17_arrivals :
    iter 117 578137911058 = 1 ∧ iter 193 5203241199521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578137911058 ↔ P 5203241199521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 578137911058 = iter 192 5203241199521 := by
  decide +kernel
/-- Cell 18 at j = 3828: u = 93347 + 3828*524288 = 2007067811, B = 1156071059218, arrivals 156/156. -/
theorem cell18_arrivals :
    iter 156 1156071059218 = 1 ∧ iter 156 10404639532961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156071059218 ↔ P 10404639532961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 821. -/
theorem cell18_meet : iter 135 1156071059218 = iter 135 10404639532961 := by
  decide +kernel
/-- Cell 28 at j = 3828: u = 409824419 + 3828*452984832 = 1734435761315, B = 999034998517522, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 999034998517522 = 1 ∧ iter 207 8991314986657697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999034998517522 ↔ P 8991314986657697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 189, value 101. -/
theorem cell28_meet : iter 189 999034998517522 = iter 189 8991314986657697 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3828: [0, 3, 5, 6, 8, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4409938 ≠ iter k 39689441 ∧
    iter k 35285266 ≠ iter k 317567393 ∧
    iter k 141117202 ≠ iter k 1270054817 ∧
    iter k 282287890 ≠ iter k 2540591009 ∧
    iter k 1129164562 ≠ iter k 10162481057 ∧
    iter k 18066992914 ≠ iter k 162602936225 ∧
    iter k 72257662738 ≠ iter k 650318964641 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3828

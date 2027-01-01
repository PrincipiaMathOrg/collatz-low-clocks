set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3446.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3446, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3446 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3446.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3446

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










/-- Cell 0 at j = 3446: u = 0 + 3446*2 = 6892, B = 3969874, arrivals 84/122. -/
theorem cell0_arrivals :
    iter 84 3969874 = 1 ∧ iter 122 35728865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3969874 ↔ P 35728865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3969874 = iter 121 35728865 := by
  decide +kernel
/-- Cell 1 at j = 3446: u = 1 + 3446*4 = 13785, B = 7940242, arrivals 131/131. -/
theorem cell1_arrivals :
    iter 131 7940242 = 1 ∧ iter 131 71462177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7940242 ↔ P 71462177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 894287. -/
theorem cell1_meet : iter 19 7940242 = iter 19 71462177 := by
  decide +kernel
/-- Cell 2 at j = 3446: u = 7 + 3446*8 = 27575, B = 15883282, arrivals 86/189. -/
theorem cell2_arrivals :
    iter 86 15883282 = 1 ∧ iter 189 142949537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15883282 ↔ P 142949537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15883282 ≠ iter k 142949537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3446: u = 11 + 3446*16 = 55147, B = 31764754, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 31764754 = 1 ∧ iter 87 285882785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31764754 ↔ P 285882785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 72, value 38. -/
theorem cell3_meet : iter 72 31764754 = iter 72 285882785 := by
  decide +kernel
/-- Cell 4 at j = 3446: u = 19 + 3446*32 = 110291, B = 63527698, arrivals 126/118. -/
theorem cell4_arrivals :
    iter 126 63527698 = 1 ∧ iter 118 571749281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63527698 ↔ P 571749281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 63527698 = iter 125 571749281 := by
  decide +kernel
/-- Cell 5 at j = 3446: u = 3 + 3446*64 = 220547, B = 127035154, arrivals 127/89. -/
theorem cell5_arrivals :
    iter 127 127035154 = 1 ∧ iter 89 1143316385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127035154 ↔ P 1143316385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 127035154 = iter 126 1143316385 := by
  decide +kernel
/-- Cell 6 at j = 3446: u = 99 + 3446*128 = 441187, B = 254123794, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 254123794 = 1 ∧ iter 90 2287114145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254123794 ↔ P 2287114145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 430292. -/
theorem cell6_meet : iter 52 254123794 = iter 52 2287114145 := by
  decide +kernel
/-- Cell 7 at j = 3446: u = 35 + 3446*256 = 882211, B = 508153618, arrivals 129/118. -/
theorem cell7_arrivals :
    iter 129 508153618 = 1 ∧ iter 118 4573382561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508153618 ↔ P 4573382561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 508153618 ≠ iter k 4573382561 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3446: u = 419 + 3446*512 = 1764771, B = 1016508178, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1016508178 = 1 ∧ iter 195 9148573601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016508178 ↔ P 9148573601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 52, value 191243. -/
theorem cell8_meet : iter 52 1016508178 = iter 52 9148573601 := by
  decide +kernel
/-- Cell 9 at j = 3446: u = 675 + 3446*1024 = 3529379, B = 2032922386, arrivals 234/177. -/
theorem cell9_arrivals :
    iter 234 2032922386 = 1 ∧ iter 177 18296301473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2032922386 ↔ P 18296301473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2032922386 ≠ iter k 18296301473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3446: u = 163 + 3446*2048 = 7057571, B = 4065160978, arrivals 94/205. -/
theorem cell10_arrivals :
    iter 94 4065160978 = 1 ∧ iter 205 36586448801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4065160978 ↔ P 36586448801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4065160978 ≠ iter k 36586448801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3446: u = 1187 + 3446*4096 = 14116003, B = 8130817810, arrivals 141/122. -/
theorem cell11_arrivals :
    iter 141 8130817810 = 1 ∧ iter 122 73177360289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8130817810 ↔ P 73177360289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8130817810 ≠ iter k 73177360289 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3446: u = 7331 + 3446*8192 = 28236963, B = 16264490770, arrivals 218/180. -/
theorem cell12_arrivals :
    iter 218 16264490770 = 1 ∧ iter 180 146380416929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16264490770 ↔ P 146380416929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 16264490770 = iter 217 146380416929 := by
  decide +kernel
/-- Cell 13 at j = 3446: u = 3235 + 3446*16384 = 56462499, B = 32522399506, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 32522399506 = 1 ∧ iter 143 292701595553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32522399506 ↔ P 292701595553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 74, value 86141. -/
theorem cell13_meet : iter 74 32522399506 = iter 74 292701595553 := by
  decide +kernel
/-- Cell 14 at j = 3446: u = 11427 + 3446*32768 = 112929955, B = 65047654162, arrivals 125/144. -/
theorem cell14_arrivals :
    iter 125 65047654162 = 1 ∧ iter 144 585428887457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65047654162 ↔ P 585428887457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65047654162 ≠ iter k 585428887457 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3446: u = 27811 + 3446*131072 = 451701923, B = 260180307730, arrivals 249/249. -/
theorem cell16_arrivals :
    iter 249 260180307730 = 1 ∧ iter 249 2341622769569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260180307730 ↔ P 2341622769569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 217306838. -/
theorem cell16_meet : iter 34 260180307730 = iter 34 2341622769569 := by
  decide +kernel
/-- Cell 17 at j = 3446: u = 224419 + 3446*262144 = 903572643, B = 520457842450, arrivals 101/185. -/
theorem cell17_arrivals :
    iter 101 520457842450 = 1 ∧ iter 185 4684120582049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520457842450 ↔ P 4684120582049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 520457842450 = iter 184 4684120582049 := by
  decide +kernel
/-- Cell 18 at j = 3446: u = 93347 + 3446*524288 = 1806789795, B = 1040710922002, arrivals 132/148. -/
theorem cell18_arrivals :
    iter 132 1040710922002 = 1 ∧ iter 148 9366398298017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040710922002 ↔ P 9366398298017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 2. -/
theorem cell18_meet : iter 147 1040710922002 = iter 147 9366398298017 := by
  decide +kernel
/-- Cell 28 at j = 3446: u = 409824419 + 3446*452984832 = 1561395555491, B = 899363839962898, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 899363839962898 = 1 ∧ iter 191 8094274559666081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899363839962898 ↔ P 8094274559666081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 173, value 101. -/
theorem cell28_meet : iter 173 899363839962898 = iter 173 8094274559666081 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3446: [2, 7, 9, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15883282 ≠ iter k 142949537 ∧
    iter k 508153618 ≠ iter k 4573382561 ∧
    iter k 2032922386 ≠ iter k 18296301473 ∧
    iter k 4065160978 ≠ iter k 36586448801 ∧
    iter k 8130817810 ≠ iter k 73177360289 ∧
    iter k 65047654162 ≠ iter k 585428887457 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3446

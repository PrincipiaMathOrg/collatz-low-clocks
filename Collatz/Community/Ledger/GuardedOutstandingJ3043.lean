set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3043.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3043, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3043 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3043.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3043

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










/-- Cell 0 at j = 3043: u = 0 + 3043*2 = 6086, B = 3505618, arrivals 125/52. -/
theorem cell0_arrivals :
    iter 125 3505618 = 1 ∧ iter 52 31550561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3505618 ↔ P 31550561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3505618 ≠ iter k 31550561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3043: u = 1 + 3043*4 = 12173, B = 7011730, arrivals 126/99. -/
theorem cell1_arrivals :
    iter 126 7011730 = 1 ∧ iter 99 63105569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7011730 ↔ P 63105569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7011730 ≠ iter k 63105569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3043: u = 7 + 3043*8 = 24351, B = 14026258, arrivals 127/103. -/
theorem cell2_arrivals :
    iter 127 14026258 = 1 ∧ iter 103 126236321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14026258 ↔ P 126236321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 14026258 = iter 126 126236321 := by
  decide +kernel
/-- Cell 3 at j = 3043: u = 11 + 3043*16 = 48699, B = 28050706, arrivals 120/193. -/
theorem cell3_arrivals :
    iter 120 28050706 = 1 ∧ iter 193 252456353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28050706 ↔ P 252456353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28050706 ≠ iter k 252456353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3043: u = 19 + 3043*32 = 97395, B = 56099602, arrivals 213/121. -/
theorem cell4_arrivals :
    iter 213 56099602 = 1 ∧ iter 121 504896417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56099602 ↔ P 504896417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 212, value 2. -/
theorem cell4_meet : iter 212 56099602 = iter 212 504896417 := by
  decide +kernel
/-- Cell 5 at j = 3043: u = 3 + 3043*64 = 194755, B = 112178962, arrivals 92/168. -/
theorem cell5_arrivals :
    iter 92 112178962 = 1 ∧ iter 168 1009610657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112178962 ↔ P 1009610657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 112178962 = iter 167 1009610657 := by
  decide +kernel
/-- Cell 6 at j = 3043: u = 99 + 3043*128 = 389603, B = 224411410, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 224411410 = 1 ∧ iter 150 2019702689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224411410 ↔ P 2019702689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 3373778. -/
theorem cell6_meet : iter 33 224411410 = iter 33 2019702689 := by
  decide +kernel
/-- Cell 7 at j = 3043: u = 35 + 3043*256 = 779043, B = 448728850, arrivals 151/178. -/
theorem cell7_arrivals :
    iter 151 448728850 = 1 ∧ iter 178 4038559649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448728850 ↔ P 4038559649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 448728850 ≠ iter k 4038559649 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3043: u = 419 + 3043*512 = 1558435, B = 897658642, arrivals 125/152. -/
theorem cell8_arrivals :
    iter 125 897658642 = 1 ∧ iter 152 8078927777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897658642 ↔ P 8078927777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 897658642 ≠ iter k 8078927777 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3043: u = 675 + 3043*1024 = 3116707, B = 1795223314, arrivals 142/199. -/
theorem cell9_arrivals :
    iter 142 1795223314 = 1 ∧ iter 199 16157009825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1795223314 ↔ P 16157009825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1795223314 ≠ iter k 16157009825 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3043: u = 163 + 3043*2048 = 6232227, B = 3589762834, arrivals 116/200. -/
theorem cell10_arrivals :
    iter 116 3589762834 = 1 ∧ iter 200 32307865505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3589762834 ↔ P 32307865505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 3589762834 = iter 199 32307865505 := by
  decide +kernel
/-- Cell 11 at j = 3043: u = 1187 + 3043*4096 = 12465315, B = 7180021522, arrivals 220/201. -/
theorem cell11_arrivals :
    iter 220 7180021522 = 1 ∧ iter 201 64620193697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7180021522 ↔ P 64620193697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7180021522 ≠ iter k 64620193697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3043: u = 7331 + 3043*8192 = 24935587, B = 14362898194, arrivals 145/145. -/
theorem cell12_arrivals :
    iter 145 14362898194 = 1 ∧ iter 145 129266083745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14362898194 ↔ P 129266083745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 541046. -/
theorem cell12_meet : iter 67 14362898194 = iter 67 129266083745 := by
  decide +kernel
/-- Cell 13 at j = 3043: u = 3235 + 3043*16384 = 49859747, B = 28719214354, arrivals 203/287. -/
theorem cell13_arrivals :
    iter 203 28719214354 = 1 ∧ iter 287 258472929185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28719214354 ↔ P 258472929185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 286, value 2. -/
theorem cell13_meet : iter 286 28719214354 = iter 286 258472929185 := by
  decide +kernel
/-- Cell 14 at j = 3043: u = 11427 + 3043*32768 = 99724451, B = 57441283858, arrivals 185/204. -/
theorem cell14_arrivals :
    iter 185 57441283858 = 1 ∧ iter 204 516971554721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57441283858 ↔ P 516971554721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57441283858 ≠ iter k 516971554721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3043: u = 27811 + 3043*131072 = 398879907, B = 229754826514, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 229754826514 = 1 ∧ iter 133 2067793438625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229754826514 ↔ P 2067793438625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 682293260. -/
theorem cell16_meet : iter 29 229754826514 = iter 29 2067793438625 := by
  decide +kernel
/-- Cell 17 at j = 3043: u = 224419 + 3043*262144 = 797928611, B = 459606880018, arrivals 245/169. -/
theorem cell17_arrivals :
    iter 245 459606880018 = 1 ∧ iter 169 4136461920161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459606880018 ↔ P 4136461920161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 244, value 2. -/
theorem cell17_meet : iter 244 459606880018 = iter 244 4136461920161 := by
  decide +kernel
/-- Cell 18 at j = 3043: u = 93347 + 3043*524288 = 1595501731, B = 919008997138, arrivals 135/227. -/
theorem cell18_arrivals :
    iter 135 919008997138 = 1 ∧ iter 227 8271080974241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919008997138 ↔ P 8271080974241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 226, value 2. -/
theorem cell18_meet : iter 226 919008997138 = iter 226 8271080974241 := by
  decide +kernel
/-- Cell 28 at j = 3043: u = 409824419 + 3043*452984832 = 1378842668195, B = 794213376880402, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 794213376880402 = 1 ∧ iter 194 7147920391923617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794213376880402 ↔ P 7147920391923617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 62, value 11819357075. -/
theorem cell28_meet : iter 62 794213376880402 = iter 62 7147920391923617 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3043: [0, 1, 3, 7, 8, 9, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3505618 ≠ iter k 31550561 ∧
    iter k 7011730 ≠ iter k 63105569 ∧
    iter k 28050706 ≠ iter k 252456353 ∧
    iter k 448728850 ≠ iter k 4038559649 ∧
    iter k 897658642 ≠ iter k 8078927777 ∧
    iter k 1795223314 ≠ iter k 16157009825 ∧
    iter k 7180021522 ≠ iter k 64620193697 ∧
    iter k 57441283858 ≠ iter k 516971554721 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3043

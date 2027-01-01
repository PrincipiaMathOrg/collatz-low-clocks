set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3594.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3594, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3594 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3594.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3594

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










/-- Cell 0 at j = 3594: u = 0 + 3594*2 = 7188, B = 4140370, arrivals 65/214. -/
theorem cell0_arrivals :
    iter 65 4140370 = 1 ∧ iter 214 37263329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4140370 ↔ P 37263329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4140370 ≠ iter k 37263329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3594: u = 1 + 3594*4 = 14377, B = 8281234, arrivals 93/112. -/
theorem cell1_arrivals :
    iter 93 8281234 = 1 ∧ iter 112 74531105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8281234 ↔ P 74531105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8281234 ≠ iter k 74531105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3594: u = 7 + 3594*8 = 28759, B = 16565266, arrivals 105/124. -/
theorem cell2_arrivals :
    iter 105 16565266 = 1 ∧ iter 124 149087393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16565266 ↔ P 149087393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16565266 ≠ iter k 149087393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3594: u = 11 + 3594*16 = 57515, B = 33128722, arrivals 95/255. -/
theorem cell3_arrivals :
    iter 95 33128722 = 1 ∧ iter 255 298158497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33128722 ↔ P 298158497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 254, value 2. -/
theorem cell3_meet : iter 254 33128722 = iter 254 298158497 := by
  decide +kernel
/-- Cell 4 at j = 3594: u = 19 + 3594*32 = 115027, B = 66255634, arrivals 134/264. -/
theorem cell4_arrivals :
    iter 134 66255634 = 1 ∧ iter 264 596300705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66255634 ↔ P 596300705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 263, value 2. -/
theorem cell4_meet : iter 263 66255634 = iter 263 596300705 := by
  decide +kernel
/-- Cell 5 at j = 3594: u = 3 + 3594*64 = 230019, B = 132491026, arrivals 173/116. -/
theorem cell5_arrivals :
    iter 173 132491026 = 1 ∧ iter 116 1192419233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132491026 ↔ P 1192419233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 132491026 ≠ iter k 1192419233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3594: u = 99 + 3594*128 = 460131, B = 265035538, arrivals 182/98. -/
theorem cell6_arrivals :
    iter 182 265035538 = 1 ∧ iter 98 2385319841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265035538 ↔ P 2385319841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 265035538 = iter 181 2385319841 := by
  decide +kernel
/-- Cell 7 at j = 3594: u = 35 + 3594*256 = 920099, B = 529977106, arrivals 118/137. -/
theorem cell7_arrivals :
    iter 118 529977106 = 1 ∧ iter 137 4769793953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529977106 ↔ P 4769793953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 529977106 ≠ iter k 4769793953 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3594: u = 419 + 3594*512 = 1840547, B = 1060155154, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1060155154 = 1 ∧ iter 176 9541396385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060155154 ↔ P 9541396385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 63753041. -/
theorem cell8_meet : iter 31 1060155154 = iter 31 9541396385 := by
  decide +kernel
/-- Cell 9 at j = 3594: u = 675 + 3594*1024 = 3680931, B = 2120216338, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 2120216338 = 1 ∧ iter 185 19081947041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2120216338 ↔ P 19081947041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 87, value 121439. -/
theorem cell9_meet : iter 87 2120216338 = iter 87 19081947041 := by
  decide +kernel
/-- Cell 10 at j = 3594: u = 163 + 3594*2048 = 7360675, B = 4239748882, arrivals 102/224. -/
theorem cell10_arrivals :
    iter 102 4239748882 = 1 ∧ iter 224 38157739937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4239748882 ↔ P 38157739937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 223, value 2. -/
theorem cell10_meet : iter 223 4239748882 = iter 223 38157739937 := by
  decide +kernel
/-- Cell 11 at j = 3594: u = 1187 + 3594*4096 = 14722211, B = 8479993618, arrivals 206/225. -/
theorem cell11_arrivals :
    iter 206 8479993618 = 1 ∧ iter 225 76319942561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8479993618 ↔ P 76319942561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8479993618 ≠ iter k 76319942561 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3594: u = 7331 + 3594*8192 = 29449379, B = 16962842386, arrivals 134/161. -/
theorem cell12_arrivals :
    iter 134 16962842386 = 1 ∧ iter 161 152665581473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16962842386 ↔ P 152665581473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16962842386 ≠ iter k 152665581473 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3594: u = 3235 + 3594*16384 = 58887331, B = 33919102738, arrivals 124/143. -/
theorem cell13_arrivals :
    iter 124 33919102738 = 1 ∧ iter 143 305271924641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33919102738 ↔ P 305271924641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33919102738 ≠ iter k 305271924641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3594: u = 11427 + 3594*32768 = 117779619, B = 67841060626, arrivals 125/182. -/
theorem cell14_arrivals :
    iter 125 67841060626 = 1 ∧ iter 182 610569545633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67841060626 ↔ P 610569545633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67841060626 ≠ iter k 610569545633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3594: u = 27811 + 3594*131072 = 471100579, B = 271353933586, arrivals 127/211. -/
theorem cell16_arrivals :
    iter 127 271353933586 = 1 ∧ iter 211 2442185402273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271353933586 ↔ P 2442185402273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 271353933586 = iter 210 2442185402273 := by
  decide +kernel
/-- Cell 17 at j = 3594: u = 224419 + 3594*262144 = 942369955, B = 542805094162, arrivals 139/128. -/
theorem cell17_arrivals :
    iter 139 542805094162 = 1 ∧ iter 128 4885245847457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542805094162 ↔ P 4885245847457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 542805094162 ≠ iter k 4885245847457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3594: u = 93347 + 3594*524288 = 1884384419, B = 1085405425426, arrivals 129/156. -/
theorem cell18_arrivals :
    iter 129 1085405425426 = 1 ∧ iter 156 9768648828833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085405425426 ↔ P 9768648828833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1085405425426 ≠ iter k 9768648828833 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3594: u = 409824419 + 3594*452984832 = 1628437310627, B = 937979890921234, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 937979890921234 = 1 ∧ iter 218 8441819018291105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937979890921234 ↔ P 8441819018291105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 95, value 863606. -/
theorem cell28_meet : iter 95 937979890921234 = iter 95 8441819018291105 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3594: [0, 1, 2, 5, 7, 11, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4140370 ≠ iter k 37263329 ∧
    iter k 8281234 ≠ iter k 74531105 ∧
    iter k 16565266 ≠ iter k 149087393 ∧
    iter k 132491026 ≠ iter k 1192419233 ∧
    iter k 529977106 ≠ iter k 4769793953 ∧
    iter k 8479993618 ≠ iter k 76319942561 ∧
    iter k 16962842386 ≠ iter k 152665581473 ∧
    iter k 33919102738 ≠ iter k 305271924641 ∧
    iter k 67841060626 ≠ iter k 610569545633 ∧
    iter k 542805094162 ≠ iter k 4885245847457 ∧
    iter k 1085405425426 ≠ iter k 9768648828833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3594

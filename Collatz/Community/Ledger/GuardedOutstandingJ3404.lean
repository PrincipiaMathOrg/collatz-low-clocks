set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3404.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3404, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3404 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3404.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3404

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










/-- Cell 0 at j = 3404: u = 0 + 3404*2 = 6808, B = 3921490, arrivals 122/84. -/
theorem cell0_arrivals :
    iter 122 3921490 = 1 ∧ iter 84 35293409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3921490 ↔ P 35293409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3921490 = iter 121 35293409 := by
  decide +kernel
/-- Cell 1 at j = 3404: u = 1 + 3404*4 = 13617, B = 7843474, arrivals 180/104. -/
theorem cell1_arrivals :
    iter 180 7843474 = 1 ∧ iter 104 70591265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7843474 ↔ P 70591265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 179, value 2. -/
theorem cell1_meet : iter 179 7843474 = iter 179 70591265 := by
  decide +kernel
/-- Cell 2 at j = 3404: u = 7 + 3404*8 = 27239, B = 15689746, arrivals 70/105. -/
theorem cell2_arrivals :
    iter 70 15689746 = 1 ∧ iter 105 141207713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15689746 ↔ P 141207713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15689746 ≠ iter k 141207713 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3404: u = 11 + 3404*16 = 54475, B = 31377682, arrivals 182/155. -/
theorem cell3_arrivals :
    iter 182 31377682 = 1 ∧ iter 155 282399137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31377682 ↔ P 282399137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31377682 ≠ iter k 282399137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3404: u = 19 + 3404*32 = 108947, B = 62753554, arrivals 107/183. -/
theorem cell4_arrivals :
    iter 107 62753554 = 1 ∧ iter 183 564781985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62753554 ↔ P 564781985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 62753554 = iter 182 564781985 := by
  decide +kernel
/-- Cell 5 at j = 3404: u = 3 + 3404*64 = 217859, B = 125486866, arrivals 89/62. -/
theorem cell5_arrivals :
    iter 89 125486866 = 1 ∧ iter 62 1129381793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125486866 ↔ P 1129381793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 125486866 ≠ iter k 1129381793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3404: u = 99 + 3404*128 = 435811, B = 251027218, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 251027218 = 1 ∧ iter 136 2259244961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251027218 ↔ P 2259244961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 62, value 302597. -/
theorem cell6_meet : iter 62 251027218 = iter 62 2259244961 := by
  decide +kernel
/-- Cell 7 at j = 3404: u = 35 + 3404*256 = 871459, B = 501960466, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 501960466 = 1 ∧ iter 121 4517644193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501960466 ↔ P 4517644193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50252726. -/
theorem cell7_meet : iter 16 501960466 = iter 16 4517644193 := by
  decide +kernel
/-- Cell 8 at j = 3404: u = 419 + 3404*512 = 1743267, B = 1004121874, arrivals 130/76. -/
theorem cell8_arrivals :
    iter 130 1004121874 = 1 ∧ iter 76 9037096865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004121874 ↔ P 9037096865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 1004121874 = iter 129 9037096865 := by
  decide +kernel
/-- Cell 9 at j = 3404: u = 675 + 3404*1024 = 3486371, B = 2008149778, arrivals 177/112. -/
theorem cell9_arrivals :
    iter 177 2008149778 = 1 ∧ iter 112 18073348001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2008149778 ↔ P 18073348001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2008149778 ≠ iter k 18073348001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3404: u = 163 + 3404*2048 = 6971555, B = 4015615762, arrivals 113/151. -/
theorem cell10_arrivals :
    iter 113 4015615762 = 1 ∧ iter 151 36140541857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4015615762 ↔ P 36140541857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 4015615762 = iter 150 36140541857 := by
  decide +kernel
/-- Cell 11 at j = 3404: u = 1187 + 3404*4096 = 13943971, B = 8031727378, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 8031727378 = 1 ∧ iter 171 72285546401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8031727378 ↔ P 72285546401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 1343162. -/
theorem cell11_meet : iter 49 8031727378 = iter 49 72285546401 := by
  decide +kernel
/-- Cell 12 at j = 3404: u = 7331 + 3404*8192 = 27892899, B = 16066309906, arrivals 80/153. -/
theorem cell12_arrivals :
    iter 80 16066309906 = 1 ∧ iter 153 144596789153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16066309906 ↔ P 144596789153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16066309906 ≠ iter k 144596789153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3404: u = 3235 + 3404*16384 = 55774371, B = 32126037778, arrivals 192/181. -/
theorem cell13_arrivals :
    iter 192 32126037778 = 1 ∧ iter 181 289134340001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32126037778 ↔ P 289134340001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32126037778 ≠ iter k 289134340001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3404: u = 11427 + 3404*32768 = 111553699, B = 64254930706, arrivals 258/258. -/
theorem cell14_arrivals :
    iter 258 64254930706 = 1 ∧ iter 258 578294376353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64254930706 ↔ P 578294376353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 76412252. -/
theorem cell14_meet : iter 43 64254930706 = iter 43 578294376353 := by
  decide +kernel
/-- Cell 16 at j = 3404: u = 27811 + 3404*131072 = 446196899, B = 257009413906, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 257009413906 = 1 ∧ iter 195 2313084725153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257009413906 ↔ P 2313084725153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 1375365359. -/
theorem cell16_meet : iter 44 257009413906 = iter 44 2313084725153 := by
  decide +kernel
/-- Cell 17 at j = 3404: u = 224419 + 3404*262144 = 892562595, B = 514116054802, arrivals 204/158. -/
theorem cell17_arrivals :
    iter 204 514116054802 = 1 ∧ iter 158 4627044493217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514116054802 ↔ P 4627044493217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 514116054802 = iter 203 4627044493217 := by
  decide +kernel
/-- Cell 18 at j = 3404: u = 93347 + 3404*524288 = 1784769699, B = 1028027346706, arrivals 186/186. -/
theorem cell18_arrivals :
    iter 186 1028027346706 = 1 ∧ iter 186 9252246120353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028027346706 ↔ P 9252246120353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 116176322. -/
theorem cell18_meet : iter 67 1028027346706 = iter 67 9252246120353 := by
  decide +kernel
/-- Cell 28 at j = 3404: u = 409824419 + 3404*452984832 = 1542370192547, B = 888405230907154, arrivals 210/351. -/
theorem cell28_arrivals :
    iter 210 888405230907154 = 1 ∧ iter 351 7995647078164385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 888405230907154 ↔ P 7995647078164385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 888405230907154 ≠ iter k 7995647078164385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3404: [2, 3, 5, 9, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15689746 ≠ iter k 141207713 ∧
    iter k 31377682 ≠ iter k 282399137 ∧
    iter k 125486866 ≠ iter k 1129381793 ∧
    iter k 2008149778 ≠ iter k 18073348001 ∧
    iter k 16066309906 ≠ iter k 144596789153 ∧
    iter k 32126037778 ≠ iter k 289134340001 ∧
    iter k 888405230907154 ≠ iter k 7995647078164385 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3404

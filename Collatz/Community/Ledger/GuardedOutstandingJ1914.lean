set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1914.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1914, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1914 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1914.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1914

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










/-- Cell 0 at j = 1914: u = 0 + 1914*2 = 3828, B = 2205010, arrivals 118/202. -/
theorem cell0_arrivals :
    iter 118 2205010 = 1 ∧ iter 202 19845089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2205010 ↔ P 19845089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 201, value 2. -/
theorem cell0_meet : iter 201 2205010 = iter 201 19845089 := by
  decide +kernel
/-- Cell 1 at j = 1914: u = 1 + 1914*4 = 7657, B = 4410514, arrivals 81/100. -/
theorem cell1_arrivals :
    iter 81 4410514 = 1 ∧ iter 100 39694625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4410514 ↔ P 39694625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4410514 ≠ iter k 39694625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1914: u = 7 + 1914*8 = 15319, B = 8823826, arrivals 101/101. -/
theorem cell2_arrivals :
    iter 101 8823826 = 1 ∧ iter 101 79414433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8823826 ↔ P 79414433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 86, value 38. -/
theorem cell2_meet : iter 86 8823826 = iter 86 79414433 := by
  decide +kernel
/-- Cell 3 at j = 1914: u = 11 + 1914*16 = 30635, B = 17645842, arrivals 178/178. -/
theorem cell3_arrivals :
    iter 178 17645842 = 1 ∧ iter 178 158812577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17645842 ↔ P 158812577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 60, value 255251. -/
theorem cell3_meet : iter 60 17645842 = iter 60 158812577 := by
  decide +kernel
/-- Cell 4 at j = 1914: u = 19 + 1914*32 = 61267, B = 35289874, arrivals 122/187. -/
theorem cell4_arrivals :
    iter 122 35289874 = 1 ∧ iter 187 317608865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35289874 ↔ P 317608865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35289874 ≠ iter k 317608865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1914: u = 3 + 1914*64 = 122499, B = 70559506, arrivals 85/142. -/
theorem cell5_arrivals :
    iter 85 70559506 = 1 ∧ iter 142 635035553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70559506 ↔ P 635035553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70559506 ≠ iter k 635035553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1914: u = 99 + 1914*128 = 245091, B = 141172498, arrivals 135/135. -/
theorem cell6_arrivals :
    iter 135 141172498 = 1 ∧ iter 135 1270552481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141172498 ↔ P 1270552481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 7753529. -/
theorem cell6_meet : iter 66 141172498 = iter 66 1270552481 := by
  decide +kernel
/-- Cell 7 at j = 1914: u = 35 + 1914*256 = 490019, B = 282251026, arrivals 106/182. -/
theorem cell7_arrivals :
    iter 106 282251026 = 1 ∧ iter 182 2540259233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282251026 ↔ P 2540259233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 181, value 2. -/
theorem cell7_meet : iter 181 282251026 = iter 181 2540259233 := by
  decide +kernel
/-- Cell 8 at j = 1914: u = 419 + 1914*512 = 980387, B = 564702994, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 564702994 = 1 ∧ iter 88 5082326945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564702994 ↔ P 5082326945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 214652774. -/
theorem cell8_meet : iter 22 564702994 = iter 22 5082326945 := by
  decide +kernel
/-- Cell 9 at j = 1914: u = 675 + 1914*1024 = 1960611, B = 1129312018, arrivals 222/222. -/
theorem cell9_arrivals :
    iter 222 1129312018 = 1 ∧ iter 222 10163808161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1129312018 ↔ P 10163808161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 87, value 5239226. -/
theorem cell9_meet : iter 87 1129312018 = iter 87 10163808161 := by
  decide +kernel
/-- Cell 10 at j = 1914: u = 163 + 1914*2048 = 3920035, B = 2257940242, arrivals 185/147. -/
theorem cell10_arrivals :
    iter 185 2257940242 = 1 ∧ iter 147 20321462177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2257940242 ↔ P 20321462177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 2. -/
theorem cell10_meet : iter 184 2257940242 = iter 184 20321462177 := by
  decide +kernel
/-- Cell 11 at j = 1914: u = 1187 + 1914*4096 = 7840931, B = 4516376338, arrivals 91/297. -/
theorem cell11_arrivals :
    iter 91 4516376338 = 1 ∧ iter 297 40647387041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4516376338 ↔ P 40647387041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 296, value 2. -/
theorem cell11_meet : iter 296 4516376338 = iter 296 40647387041 := by
  decide +kernel
/-- Cell 12 at j = 1914: u = 7331 + 1914*8192 = 15686819, B = 9035607826, arrivals 252/92. -/
theorem cell12_arrivals :
    iter 252 9035607826 = 1 ∧ iter 92 81320470433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9035607826 ↔ P 81320470433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 251, value 2. -/
theorem cell12_meet : iter 251 9035607826 = iter 251 81320470433 := by
  decide +kernel
/-- Cell 13 at j = 1914: u = 3235 + 1914*16384 = 31362211, B = 18064633618, arrivals 93/196. -/
theorem cell13_arrivals :
    iter 93 18064633618 = 1 ∧ iter 196 162581702561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18064633618 ↔ P 162581702561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18064633618 ≠ iter k 162581702561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1914: u = 11427 + 1914*32768 = 62729379, B = 36132122386, arrivals 113/113. -/
theorem cell14_arrivals :
    iter 113 36132122386 = 1 ∧ iter 113 325189101473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36132122386 ↔ P 325189101473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 24169772. -/
theorem cell14_meet : iter 47 36132122386 = iter 47 325189101473 := by
  decide +kernel
/-- Cell 16 at j = 1914: u = 27811 + 1914*131072 = 250899619, B = 144518180626, arrivals 199/199. -/
theorem cell16_arrivals :
    iter 199 144518180626 = 1 ∧ iter 199 1300663625633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144518180626 ↔ P 1300663625633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 130, value 29531. -/
theorem cell16_meet : iter 130 144518180626 = iter 130 1300663625633 := by
  decide +kernel
/-- Cell 17 at j = 1914: u = 224419 + 1914*262144 = 501968035, B = 289133588242, arrivals 173/154. -/
theorem cell17_arrivals :
    iter 173 289133588242 = 1 ∧ iter 154 2602202294177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289133588242 ↔ P 2602202294177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 289133588242 ≠ iter k 2602202294177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1914: u = 93347 + 1914*524288 = 1003580579, B = 578062413586, arrivals 174/155. -/
theorem cell18_arrivals :
    iter 174 578062413586 = 1 ∧ iter 155 5202561722273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578062413586 ↔ P 5202561722273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 578062413586 ≠ iter k 5202561722273 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1914: u = 409824419 + 1914*452984832 = 867422792867, B = 499635528691474, arrivals 290/290. -/
theorem cell28_arrivals :
    iter 290 499635528691474 = 1 ∧ iter 290 4496719758223265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499635528691474 ↔ P 4496719758223265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 186, value 3602. -/
theorem cell28_meet : iter 186 499635528691474 = iter 186 4496719758223265 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1914: [1, 4, 5, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4410514 ≠ iter k 39694625 ∧
    iter k 35289874 ≠ iter k 317608865 ∧
    iter k 70559506 ≠ iter k 635035553 ∧
    iter k 18064633618 ≠ iter k 162581702561 ∧
    iter k 289133588242 ≠ iter k 2602202294177 ∧
    iter k 578062413586 ≠ iter k 5202561722273 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1914

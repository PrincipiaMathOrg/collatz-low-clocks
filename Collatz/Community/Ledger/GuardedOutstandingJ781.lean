set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 781.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 781, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 781 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 781.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ781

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










/-- Cell 0 at j = 781: u = 0 + 781*2 = 1562, B = 899794, arrivals 131/93. -/
theorem cell0_arrivals :
    iter 131 899794 = 1 ∧ iter 93 8098145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899794 ↔ P 8098145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 899794 = iter 130 8098145 := by
  decide +kernel
/-- Cell 1 at j = 781: u = 1 + 781*4 = 3125, B = 1800082, arrivals 151/124. -/
theorem cell1_arrivals :
    iter 151 1800082 = 1 ∧ iter 124 16200737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1800082 ↔ P 16200737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1800082 ≠ iter k 16200737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 781: u = 7 + 781*8 = 6255, B = 3602962, arrivals 79/133. -/
theorem cell2_arrivals :
    iter 79 3602962 = 1 ∧ iter 133 32426657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3602962 ↔ P 32426657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 3602962 = iter 132 32426657 := by
  decide +kernel
/-- Cell 3 at j = 781: u = 11 + 781*16 = 12507, B = 7204114, arrivals 153/134. -/
theorem cell3_arrivals :
    iter 153 7204114 = 1 ∧ iter 134 64837025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7204114 ↔ P 64837025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7204114 ≠ iter k 64837025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 781: u = 19 + 781*32 = 25011, B = 14406418, arrivals 81/100. -/
theorem cell4_arrivals :
    iter 81 14406418 = 1 ∧ iter 100 129657761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14406418 ↔ P 129657761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14406418 ≠ iter k 129657761 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 781: u = 3 + 781*64 = 49987, B = 28792594, arrivals 239/166. -/
theorem cell5_arrivals :
    iter 239 28792594 = 1 ∧ iter 166 259133345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28792594 ↔ P 259133345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 28792594 ≠ iter k 259133345 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 781: u = 99 + 781*128 = 100067, B = 57638674, arrivals 175/129. -/
theorem cell6_arrivals :
    iter 175 57638674 = 1 ∧ iter 129 518748065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57638674 ↔ P 518748065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 57638674 = iter 174 518748065 := by
  decide +kernel
/-- Cell 7 at j = 781: u = 35 + 781*256 = 199971, B = 115183378, arrivals 152/130. -/
theorem cell7_arrivals :
    iter 152 115183378 = 1 ∧ iter 130 1036650401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115183378 ↔ P 1036650401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 151, value 2. -/
theorem cell7_meet : iter 151 115183378 = iter 151 1036650401 := by
  decide +kernel
/-- Cell 8 at j = 781: u = 419 + 781*512 = 400291, B = 230567698, arrivals 69/177. -/
theorem cell8_arrivals :
    iter 69 230567698 = 1 ∧ iter 177 2075109281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230567698 ↔ P 2075109281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 176, value 2. -/
theorem cell8_meet : iter 176 230567698 = iter 176 2075109281 := by
  decide +kernel
/-- Cell 9 at j = 781: u = 675 + 781*1024 = 800419, B = 461041426, arrivals 132/86. -/
theorem cell9_arrivals :
    iter 132 461041426 = 1 ∧ iter 86 4149372833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461041426 ↔ P 4149372833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 131, value 2. -/
theorem cell9_meet : iter 131 461041426 = iter 131 4149372833 := by
  decide +kernel
/-- Cell 10 at j = 781: u = 163 + 781*2048 = 1599651, B = 921399058, arrivals 106/152. -/
theorem cell10_arrivals :
    iter 106 921399058 = 1 ∧ iter 152 8292591521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921399058 ↔ P 8292591521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 921399058 = iter 151 8292591521 := by
  decide +kernel
/-- Cell 11 at j = 781: u = 1187 + 781*4096 = 3200163, B = 1843293970, arrivals 115/142. -/
theorem cell11_arrivals :
    iter 115 1843293970 = 1 ∧ iter 142 16589645729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1843293970 ↔ P 16589645729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1843293970 ≠ iter k 16589645729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 781: u = 7331 + 781*8192 = 6405283, B = 3689443090, arrivals 124/181. -/
theorem cell12_arrivals :
    iter 124 3689443090 = 1 ∧ iter 181 33204987809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3689443090 ↔ P 33204987809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3689443090 ≠ iter k 33204987809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 781: u = 3235 + 781*16384 = 12799139, B = 7372304146, arrivals 106/117. -/
theorem cell13_arrivals :
    iter 106 7372304146 = 1 ∧ iter 117 66350737313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7372304146 ↔ P 66350737313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7372304146 ≠ iter k 66350737313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 781: u = 11427 + 781*32768 = 25603235, B = 14747463442, arrivals 110/240. -/
theorem cell14_arrivals :
    iter 110 14747463442 = 1 ∧ iter 240 132727170977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14747463442 ↔ P 132727170977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 239, value 2. -/
theorem cell14_meet : iter 239 14747463442 = iter 239 132727170977 := by
  decide +kernel
/-- Cell 16 at j = 781: u = 27811 + 781*131072 = 102395043, B = 58979544850, arrivals 185/161. -/
theorem cell16_arrivals :
    iter 185 58979544850 = 1 ∧ iter 161 530815903649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58979544850 ↔ P 530815903649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 184, value 2. -/
theorem cell16_meet : iter 184 58979544850 = iter 184 530815903649 := by
  decide +kernel
/-- Cell 17 at j = 781: u = 224419 + 781*262144 = 204958883, B = 118056316690, arrivals 113/178. -/
theorem cell17_arrivals :
    iter 113 118056316690 = 1 ∧ iter 178 1062506850209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118056316690 ↔ P 1062506850209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 118056316690 ≠ iter k 1062506850209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 781: u = 93347 + 781*524288 = 409562275, B = 235907870482, arrivals 79/149. -/
theorem cell18_arrivals :
    iter 79 235907870482 = 1 ∧ iter 149 2123170834337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235907870482 ↔ P 2123170834337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 148, value 2. -/
theorem cell18_meet : iter 148 235907870482 = iter 148 2123170834337 := by
  decide +kernel
/-- Cell 28 at j = 781: u = 409824419 + 781*452984832 = 354190978211, B = 204014003449618, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 204014003449618 = 1 ∧ iter 230 1836126031046561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204014003449618 ↔ P 1836126031046561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 82, value 512921051. -/
theorem cell28_meet : iter 82 204014003449618 = iter 82 1836126031046561 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 781: [1, 3, 4, 5, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1800082 ≠ iter k 16200737 ∧
    iter k 7204114 ≠ iter k 64837025 ∧
    iter k 14406418 ≠ iter k 129657761 ∧
    iter k 28792594 ≠ iter k 259133345 ∧
    iter k 1843293970 ≠ iter k 16589645729 ∧
    iter k 3689443090 ≠ iter k 33204987809 ∧
    iter k 7372304146 ≠ iter k 66350737313 ∧
    iter k 118056316690 ≠ iter k 1062506850209 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ781

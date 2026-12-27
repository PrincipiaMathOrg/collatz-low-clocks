set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3027.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3027, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3027 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3027.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3027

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










/-- Cell 0 at j = 3027: u = 0 + 3027*2 = 6054, B = 3487186, arrivals 60/133. -/
theorem cell0_arrivals :
    iter 60 3487186 = 1 ∧ iter 133 31384673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3487186 ↔ P 31384673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3487186 ≠ iter k 31384673 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3027: u = 1 + 3027*4 = 12109, B = 6974866, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 6974866 = 1 ∧ iter 107 62773793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6974866 ↔ P 62773793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 84, value 119. -/
theorem cell1_meet : iter 84 6974866 = iter 84 62773793 := by
  decide +kernel
/-- Cell 2 at j = 3027: u = 7 + 3027*8 = 24223, B = 13952530, arrivals 73/146. -/
theorem cell2_arrivals :
    iter 73 13952530 = 1 ∧ iter 146 125572769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13952530 ↔ P 125572769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13952530 ≠ iter k 125572769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3027: u = 11 + 3027*16 = 48443, B = 27903250, arrivals 139/277. -/
theorem cell3_arrivals :
    iter 139 27903250 = 1 ∧ iter 277 251129249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27903250 ↔ P 251129249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 276, value 2. -/
theorem cell3_meet : iter 276 27903250 = iter 276 251129249 := by
  decide +kernel
/-- Cell 4 at j = 3027: u = 19 + 3027*32 = 96883, B = 55804690, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 55804690 = 1 ∧ iter 137 502242209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55804690 ↔ P 502242209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 50, value 41996. -/
theorem cell4_meet : iter 50 55804690 = iter 50 502242209 := by
  decide +kernel
/-- Cell 5 at j = 3027: u = 3 + 3027*64 = 193731, B = 111589138, arrivals 130/141. -/
theorem cell5_arrivals :
    iter 130 111589138 = 1 ∧ iter 141 1004302241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111589138 ↔ P 1004302241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111589138 ≠ iter k 1004302241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3027: u = 99 + 3027*128 = 387555, B = 223231762, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 223231762 = 1 ∧ iter 131 2009085857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223231762 ↔ P 2009085857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 125, value 20. -/
theorem cell6_meet : iter 125 223231762 = iter 125 2009085857 := by
  decide +kernel
/-- Cell 7 at j = 3027: u = 35 + 3027*256 = 774947, B = 446369554, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 446369554 = 1 ∧ iter 140 4017325985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446369554 ↔ P 4017325985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 150819833. -/
theorem cell7_meet : iter 19 446369554 = iter 19 4017325985 := by
  decide +kernel
/-- Cell 8 at j = 3027: u = 419 + 3027*512 = 1550243, B = 892940050, arrivals 114/217. -/
theorem cell8_arrivals :
    iter 114 892940050 = 1 ∧ iter 217 8036460449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892940050 ↔ P 8036460449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 892940050 ≠ iter k 8036460449 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3027: u = 675 + 3027*1024 = 3100323, B = 1785786130, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1785786130 = 1 ∧ iter 115 16072075169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1785786130 ↔ P 16072075169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 895922. -/
theorem cell9_meet : iter 49 1785786130 = iter 49 16072075169 := by
  decide +kernel
/-- Cell 10 at j = 3027: u = 163 + 3027*2048 = 6199459, B = 3570888466, arrivals 143/143. -/
theorem cell10_arrivals :
    iter 143 3570888466 = 1 ∧ iter 143 32137996193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3570888466 ↔ P 32137996193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 84, value 6734. -/
theorem cell10_meet : iter 84 3570888466 = iter 84 32137996193 := by
  decide +kernel
/-- Cell 11 at j = 3027: u = 1187 + 3027*4096 = 12399779, B = 7142272786, arrivals 117/212. -/
theorem cell11_arrivals :
    iter 117 7142272786 = 1 ∧ iter 212 64280455073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7142272786 ↔ P 64280455073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7142272786 ≠ iter k 64280455073 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3027: u = 7331 + 3027*8192 = 24804515, B = 14287400722, arrivals 145/221. -/
theorem cell12_arrivals :
    iter 145 14287400722 = 1 ∧ iter 221 128586606497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14287400722 ↔ P 128586606497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 14287400722 = iter 220 128586606497 := by
  decide +kernel
/-- Cell 13 at j = 3027: u = 3235 + 3027*16384 = 49597603, B = 28568219410, arrivals 146/184. -/
theorem cell13_arrivals :
    iter 146 28568219410 = 1 ∧ iter 184 257113974689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28568219410 ↔ P 257113974689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 28568219410 = iter 183 257113974689 := by
  decide +kernel
/-- Cell 14 at j = 3027: u = 11427 + 3027*32768 = 99200163, B = 57139293970, arrivals 120/215. -/
theorem cell14_arrivals :
    iter 120 57139293970 = 1 ∧ iter 215 514253645729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57139293970 ↔ P 514253645729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57139293970 ≠ iter k 514253645729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3027: u = 27811 + 3027*131072 = 396782755, B = 228546866962, arrivals 122/122. -/
theorem cell16_arrivals :
    iter 122 228546866962 = 1 ∧ iter 122 2056921802657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228546866962 ↔ P 2056921802657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 1018059050. -/
theorem cell16_meet : iter 30 228546866962 = iter 30 2056921802657 := by
  decide +kernel
/-- Cell 17 at j = 3027: u = 224419 + 3027*262144 = 793734307, B = 457190960914, arrivals 226/226. -/
theorem cell17_arrivals :
    iter 226 457190960914 = 1 ∧ iter 226 4114718648225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457190960914 ↔ P 4114718648225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 53, value 14335670. -/
theorem cell17_meet : iter 53 457190960914 = iter 53 4114718648225 := by
  decide +kernel
/-- Cell 18 at j = 3027: u = 93347 + 3027*524288 = 1587113123, B = 914177158930, arrivals 143/151. -/
theorem cell18_arrivals :
    iter 143 914177158930 = 1 ∧ iter 151 8227594430369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914177158930 ↔ P 8227594430369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 150, value 2. -/
theorem cell18_meet : iter 150 914177158930 = iter 150 8227594430369 := by
  decide +kernel
/-- Cell 28 at j = 3027: u = 409824419 + 3027*452984832 = 1371594910883, B = 790038668668690, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 790038668668690 = 1 ∧ iter 159 7110348018018209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790038668668690 ↔ P 7110348018018209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 84, value 496568198. -/
theorem cell28_meet : iter 84 790038668668690 = iter 84 7110348018018209 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3027: [0, 2, 5, 8, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3487186 ≠ iter k 31384673 ∧
    iter k 13952530 ≠ iter k 125572769 ∧
    iter k 111589138 ≠ iter k 1004302241 ∧
    iter k 892940050 ≠ iter k 8036460449 ∧
    iter k 7142272786 ≠ iter k 64280455073 ∧
    iter k 57139293970 ≠ iter k 514253645729 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3027

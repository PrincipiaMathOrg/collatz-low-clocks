set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 870.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 870, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 870 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 870.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ870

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










/-- Cell 0 at j = 870: u = 0 + 870*2 = 1740, B = 1002322, arrivals 166/177. -/
theorem cell0_arrivals :
    iter 166 1002322 = 1 ∧ iter 177 9020897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002322 ↔ P 9020897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1002322 ≠ iter k 9020897 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 870: u = 1 + 870*4 = 3481, B = 2005138, arrivals 140/140. -/
theorem cell1_arrivals :
    iter 140 2005138 = 1 ∧ iter 140 18046241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2005138 ↔ P 18046241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 254063. -/
theorem cell1_meet : iter 22 2005138 = iter 22 18046241 := by
  decide +kernel
/-- Cell 2 at j = 870: u = 7 + 870*8 = 6967, B = 4013074, arrivals 111/233. -/
theorem cell2_arrivals :
    iter 111 4013074 = 1 ∧ iter 233 36117665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4013074 ↔ P 36117665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 232, value 2. -/
theorem cell2_meet : iter 232 4013074 = iter 232 36117665 := by
  decide +kernel
/-- Cell 3 at j = 870: u = 11 + 870*16 = 13931, B = 8024338, arrivals 104/104. -/
theorem cell3_arrivals :
    iter 104 8024338 = 1 ∧ iter 104 72219041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8024338 ↔ P 72219041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 160850. -/
theorem cell3_meet : iter 31 8024338 = iter 31 72219041 := by
  decide +kernel
/-- Cell 4 at j = 870: u = 19 + 870*32 = 27859, B = 16046866, arrivals 124/113. -/
theorem cell4_arrivals :
    iter 124 16046866 = 1 ∧ iter 113 144421793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16046866 ↔ P 144421793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16046866 ≠ iter k 144421793 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 870: u = 3 + 870*64 = 55683, B = 32073490, arrivals 255/171. -/
theorem cell5_arrivals :
    iter 255 32073490 = 1 ∧ iter 171 288661409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32073490 ↔ P 288661409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 254, value 2. -/
theorem cell5_meet : iter 254 32073490 = iter 254 288661409 := by
  decide +kernel
/-- Cell 6 at j = 870: u = 99 + 870*128 = 111459, B = 64200466, arrivals 107/164. -/
theorem cell6_arrivals :
    iter 107 64200466 = 1 ∧ iter 164 577804193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64200466 ↔ P 577804193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 64200466 ≠ iter k 577804193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 870: u = 35 + 870*256 = 222755, B = 128306962, arrivals 84/127. -/
theorem cell7_arrivals :
    iter 84 128306962 = 1 ∧ iter 127 1154762657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128306962 ↔ P 1154762657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 128306962 ≠ iter k 1154762657 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 870: u = 419 + 870*512 = 445859, B = 256814866, arrivals 101/109. -/
theorem cell8_arrivals :
    iter 101 256814866 = 1 ∧ iter 109 2311333793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256814866 ↔ P 2311333793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 108, value 2. -/
theorem cell8_meet : iter 108 256814866 = iter 108 2311333793 := by
  decide +kernel
/-- Cell 9 at j = 870: u = 675 + 870*1024 = 891555, B = 513535762, arrivals 110/259. -/
theorem cell9_arrivals :
    iter 110 513535762 = 1 ∧ iter 259 4621821857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513535762 ↔ P 4621821857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 513535762 ≠ iter k 4621821857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 870: u = 163 + 870*2048 = 1781923, B = 1026387730, arrivals 103/176. -/
theorem cell10_arrivals :
    iter 103 1026387730 = 1 ∧ iter 176 9237489569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026387730 ↔ P 9237489569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1026387730 ≠ iter k 9237489569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 870: u = 1187 + 870*4096 = 3564707, B = 2053271314, arrivals 88/88. -/
theorem cell11_arrivals :
    iter 88 2053271314 = 1 ∧ iter 88 18479441825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2053271314 ↔ P 18479441825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 3255680. -/
theorem cell11_meet : iter 41 2053271314 = iter 41 18479441825 := by
  decide +kernel
/-- Cell 12 at j = 870: u = 7331 + 870*8192 = 7134371, B = 4109397778, arrivals 113/170. -/
theorem cell12_arrivals :
    iter 113 4109397778 = 1 ∧ iter 170 36984580001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4109397778 ↔ P 36984580001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4109397778 ≠ iter k 36984580001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 870: u = 3235 + 870*16384 = 14257315, B = 8212213522, arrivals 90/125. -/
theorem cell13_arrivals :
    iter 90 8212213522 = 1 ∧ iter 125 73909921697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8212213522 ↔ P 73909921697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8212213522 ≠ iter k 73909921697 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 870: u = 11427 + 870*32768 = 28519587, B = 16427282194, arrivals 123/226. -/
theorem cell14_arrivals :
    iter 123 16427282194 = 1 ∧ iter 226 147845539745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16427282194 ↔ P 147845539745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16427282194 ≠ iter k 147845539745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 870: u = 27811 + 870*131072 = 114060451, B = 65698819858, arrivals 128/163. -/
theorem cell16_arrivals :
    iter 128 65698819858 = 1 ∧ iter 163 591289378721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65698819858 ↔ P 591289378721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 65698819858 ≠ iter k 591289378721 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 870: u = 224419 + 870*262144 = 228289699, B = 131494866706, arrivals 94/164. -/
theorem cell17_arrivals :
    iter 94 131494866706 = 1 ∧ iter 164 1183453800353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131494866706 ↔ P 1183453800353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 131494866706 = iter 163 1183453800353 := by
  decide +kernel
/-- Cell 18 at j = 870: u = 93347 + 870*524288 = 456223907, B = 262784970514, arrivals 130/165. -/
theorem cell18_arrivals :
    iter 130 262784970514 = 1 ∧ iter 165 2365064734625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262784970514 ↔ P 2365064734625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 262784970514 ≠ iter k 2365064734625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 870: u = 409824419 + 870*452984832 = 394506628259, B = 227235817877266, arrivals 181/246. -/
theorem cell28_arrivals :
    iter 181 227235817877266 = 1 ∧ iter 246 2045122360895393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227235817877266 ↔ P 2045122360895393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 227235817877266 ≠ iter k 2045122360895393 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 870: [0, 4, 6, 7, 9, 10, 12, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1002322 ≠ iter k 9020897 ∧
    iter k 16046866 ≠ iter k 144421793 ∧
    iter k 64200466 ≠ iter k 577804193 ∧
    iter k 128306962 ≠ iter k 1154762657 ∧
    iter k 513535762 ≠ iter k 4621821857 ∧
    iter k 1026387730 ≠ iter k 9237489569 ∧
    iter k 4109397778 ≠ iter k 36984580001 ∧
    iter k 8212213522 ≠ iter k 73909921697 ∧
    iter k 16427282194 ≠ iter k 147845539745 ∧
    iter k 65698819858 ≠ iter k 591289378721 ∧
    iter k 262784970514 ≠ iter k 2365064734625 ∧
    iter k 227235817877266 ≠ iter k 2045122360895393 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ870

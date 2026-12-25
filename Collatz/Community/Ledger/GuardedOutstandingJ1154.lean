set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1154.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1154, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1154 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1154.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1154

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










/-- Cell 0 at j = 1154: u = 0 + 1154*2 = 2308, B = 1329490, arrivals 141/149. -/
theorem cell0_arrivals :
    iter 141 1329490 = 1 ∧ iter 149 11965409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1329490 ↔ P 11965409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 1329490 = iter 148 11965409 := by
  decide +kernel
/-- Cell 1 at j = 1154: u = 1 + 1154*4 = 4617, B = 2659474, arrivals 85/58. -/
theorem cell1_arrivals :
    iter 85 2659474 = 1 ∧ iter 58 23935265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2659474 ↔ P 23935265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2659474 ≠ iter k 23935265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1154: u = 7 + 1154*8 = 9239, B = 5321746, arrivals 81/113. -/
theorem cell2_arrivals :
    iter 81 5321746 = 1 ∧ iter 113 47895713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5321746 ↔ P 47895713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 5321746 = iter 112 47895713 := by
  decide +kernel
/-- Cell 3 at j = 1154: u = 11 + 1154*16 = 18475, B = 10641682, arrivals 106/209. -/
theorem cell3_arrivals :
    iter 106 10641682 = 1 ∧ iter 209 95775137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10641682 ↔ P 95775137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10641682 ≠ iter k 95775137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1154: u = 19 + 1154*32 = 36947, B = 21281554, arrivals 69/191. -/
theorem cell4_arrivals :
    iter 69 21281554 = 1 ∧ iter 191 191533985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21281554 ↔ P 191533985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 21281554 = iter 190 191533985 := by
  decide +kernel
/-- Cell 5 at j = 1154: u = 3 + 1154*64 = 73859, B = 42542866, arrivals 154/89. -/
theorem cell5_arrivals :
    iter 154 42542866 = 1 ∧ iter 89 382885793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42542866 ↔ P 382885793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42542866 ≠ iter k 382885793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1154: u = 99 + 1154*128 = 147811, B = 85139218, arrivals 212/117. -/
theorem cell6_arrivals :
    iter 212 85139218 = 1 ∧ iter 117 766252961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85139218 ↔ P 766252961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 85139218 ≠ iter k 766252961 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1154: u = 35 + 1154*256 = 295459, B = 170184466, arrivals 213/64. -/
theorem cell7_arrivals :
    iter 213 170184466 = 1 ∧ iter 64 1531660193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170184466 ↔ P 1531660193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 170184466 ≠ iter k 1531660193 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1154: u = 419 + 1154*512 = 591267, B = 340569874, arrivals 168/168. -/
theorem cell8_arrivals :
    iter 168 340569874 = 1 ∧ iter 168 3065128865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340569874 ↔ P 3065128865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 15360275. -/
theorem cell8_meet : iter 33 340569874 = iter 33 3065128865 := by
  decide +kernel
/-- Cell 9 at j = 1154: u = 675 + 1154*1024 = 1182371, B = 681045778, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 681045778 = 1 ∧ iter 169 6129412001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681045778 ↔ P 6129412001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 10238771. -/
theorem cell9_meet : iter 33 681045778 = iter 33 6129412001 := by
  decide +kernel
/-- Cell 10 at j = 1154: u = 163 + 1154*2048 = 2363555, B = 1361407762, arrivals 94/173. -/
theorem cell10_arrivals :
    iter 94 1361407762 = 1 ∧ iter 173 12252669857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1361407762 ↔ P 12252669857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1361407762 ≠ iter k 12252669857 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1154: u = 1187 + 1154*4096 = 4727971, B = 2723311378, arrivals 90/125. -/
theorem cell11_arrivals :
    iter 90 2723311378 = 1 ∧ iter 125 24509802401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2723311378 ↔ P 24509802401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2723311378 ≠ iter k 24509802401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1154: u = 7331 + 1154*8192 = 9460899, B = 5449477906, arrivals 91/123. -/
theorem cell12_arrivals :
    iter 91 5449477906 = 1 ∧ iter 123 49045301153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5449477906 ↔ P 49045301153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 2. -/
theorem cell12_meet : iter 122 5449477906 = iter 122 49045301153 := by
  decide +kernel
/-- Cell 13 at j = 1154: u = 3235 + 1154*16384 = 18910371, B = 10892373778, arrivals 108/246. -/
theorem cell13_arrivals :
    iter 108 10892373778 = 1 ∧ iter 246 98031364001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10892373778 ↔ P 98031364001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 245, value 2. -/
theorem cell13_meet : iter 245 10892373778 = iter 245 98031364001 := by
  decide +kernel
/-- Cell 14 at j = 1154: u = 11427 + 1154*32768 = 37825699, B = 21787602706, arrivals 117/201. -/
theorem cell14_arrivals :
    iter 117 21787602706 = 1 ∧ iter 201 196088424353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21787602706 ↔ P 196088424353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 200, value 2. -/
theorem cell14_meet : iter 200 21787602706 = iter 200 196088424353 := by
  decide +kernel
/-- Cell 16 at j = 1154: u = 27811 + 1154*131072 = 151284899, B = 87140101906, arrivals 100/100. -/
theorem cell16_arrivals :
    iter 100 87140101906 = 1 ∧ iter 100 784260917153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87140101906 ↔ P 784260917153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 129388151. -/
theorem cell16_meet : iter 30 87140101906 = iter 30 784260917153 := by
  decide +kernel
/-- Cell 17 at j = 1154: u = 224419 + 1154*262144 = 302738595, B = 174377430802, arrivals 96/128. -/
theorem cell17_arrivals :
    iter 96 174377430802 = 1 ∧ iter 128 1569396877217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174377430802 ↔ P 1569396877217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 127, value 2. -/
theorem cell17_meet : iter 127 174377430802 = iter 127 1569396877217 := by
  decide +kernel
/-- Cell 18 at j = 1154: u = 93347 + 1154*524288 = 605121699, B = 348550098706, arrivals 181/224. -/
theorem cell18_arrivals :
    iter 181 348550098706 = 1 ∧ iter 224 3136950888353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348550098706 ↔ P 3136950888353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 348550098706 ≠ iter k 3136950888353 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1154: u = 409824419 + 1154*452984832 = 523154320547, B = 301336888635154, arrivals 302/275. -/
theorem cell28_arrivals :
    iter 302 301336888635154 = 1 ∧ iter 275 2712031997716385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301336888635154 ↔ P 2712031997716385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 301336888635154 ≠ iter k 2712031997716385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1154: [1, 3, 5, 6, 7, 10, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2659474 ≠ iter k 23935265 ∧
    iter k 10641682 ≠ iter k 95775137 ∧
    iter k 42542866 ≠ iter k 382885793 ∧
    iter k 85139218 ≠ iter k 766252961 ∧
    iter k 170184466 ≠ iter k 1531660193 ∧
    iter k 1361407762 ≠ iter k 12252669857 ∧
    iter k 2723311378 ≠ iter k 24509802401 ∧
    iter k 348550098706 ≠ iter k 3136950888353 ∧
    iter k 301336888635154 ≠ iter k 2712031997716385 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1154

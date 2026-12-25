set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2756.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2756, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2756 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2756.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2756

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










/-- Cell 0 at j = 2756: u = 0 + 2756*2 = 5512, B = 3174994, arrivals 71/258. -/
theorem cell0_arrivals :
    iter 71 3174994 = 1 ∧ iter 258 28574945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3174994 ↔ P 28574945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3174994 ≠ iter k 28574945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2756: u = 1 + 2756*4 = 11025, B = 6350482, arrivals 129/102. -/
theorem cell1_arrivals :
    iter 129 6350482 = 1 ∧ iter 102 57154337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6350482 ↔ P 57154337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6350482 ≠ iter k 57154337 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2756: u = 7 + 2756*8 = 22055, B = 12703762, arrivals 130/130. -/
theorem cell2_arrivals :
    iter 130 12703762 = 1 ∧ iter 130 114333857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12703762 ↔ P 114333857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 20, value 715394. -/
theorem cell2_meet : iter 20 12703762 = iter 20 114333857 := by
  decide +kernel
/-- Cell 3 at j = 2756: u = 11 + 2756*16 = 44107, B = 25405714, arrivals 131/120. -/
theorem cell3_arrivals :
    iter 131 25405714 = 1 ∧ iter 120 228651425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25405714 ↔ P 228651425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25405714 ≠ iter k 228651425 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2756: u = 19 + 2756*32 = 88211, B = 50809618, arrivals 105/159. -/
theorem cell4_arrivals :
    iter 105 50809618 = 1 ∧ iter 159 457286561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50809618 ↔ P 457286561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 50809618 = iter 158 457286561 := by
  decide +kernel
/-- Cell 5 at j = 2756: u = 3 + 2756*64 = 176387, B = 101598994, arrivals 160/160. -/
theorem cell5_arrivals :
    iter 160 101598994 = 1 ∧ iter 160 914390945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101598994 ↔ P 914390945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 10861715. -/
theorem cell5_meet : iter 27 101598994 = iter 27 914390945 := by
  decide +kernel
/-- Cell 6 at j = 2756: u = 99 + 2756*128 = 352867, B = 203251474, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 203251474 = 1 ∧ iter 134 1829263265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203251474 ↔ P 1829263265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 4828700. -/
theorem cell6_meet : iter 26 203251474 = iter 26 1829263265 := by
  decide +kernel
/-- Cell 7 at j = 2756: u = 35 + 2756*256 = 705571, B = 406408978, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 406408978 = 1 ∧ iter 124 3657680801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406408978 ↔ P 3657680801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40686788. -/
theorem cell7_meet : iter 16 406408978 = iter 16 3657680801 := by
  decide +kernel
/-- Cell 8 at j = 2756: u = 419 + 2756*512 = 1411491, B = 813018898, arrivals 125/109. -/
theorem cell8_arrivals :
    iter 125 813018898 = 1 ∧ iter 109 7317170081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813018898 ↔ P 7317170081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 124, value 2. -/
theorem cell8_meet : iter 124 813018898 = iter 124 7317170081 := by
  decide +kernel
/-- Cell 9 at j = 2756: u = 675 + 2756*1024 = 2822819, B = 1625943826, arrivals 202/175. -/
theorem cell9_arrivals :
    iter 202 1625943826 = 1 ∧ iter 175 14633494433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1625943826 ↔ P 14633494433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1625943826 ≠ iter k 14633494433 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2756: u = 163 + 2756*2048 = 5644451, B = 3251203858, arrivals 111/146. -/
theorem cell10_arrivals :
    iter 111 3251203858 = 1 ∧ iter 146 29260834721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3251203858 ↔ P 29260834721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3251203858 ≠ iter k 29260834721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2756: u = 1187 + 2756*4096 = 11289763, B = 6502903570, arrivals 166/139. -/
theorem cell11_arrivals :
    iter 166 6502903570 = 1 ∧ iter 139 58526132129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6502903570 ↔ P 58526132129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6502903570 ≠ iter k 58526132129 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2756: u = 7331 + 2756*8192 = 22584483, B = 13008662290, arrivals 113/129. -/
theorem cell12_arrivals :
    iter 113 13008662290 = 1 ∧ iter 129 117077960609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13008662290 ↔ P 117077960609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 128, value 2. -/
theorem cell12_meet : iter 128 13008662290 = iter 128 117077960609 := by
  decide +kernel
/-- Cell 13 at j = 2756: u = 3235 + 2756*16384 = 45157539, B = 26010742546, arrivals 149/187. -/
theorem cell13_arrivals :
    iter 149 26010742546 = 1 ∧ iter 187 234096682913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26010742546 ↔ P 234096682913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 26010742546 = iter 186 234096682913 := by
  decide +kernel
/-- Cell 14 at j = 2756: u = 11427 + 2756*32768 = 90320035, B = 52024340242, arrivals 115/161. -/
theorem cell14_arrivals :
    iter 115 52024340242 = 1 ∧ iter 161 468219062177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52024340242 ↔ P 468219062177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 160, value 2. -/
theorem cell14_meet : iter 160 52024340242 = iter 160 468219062177 := by
  decide +kernel
/-- Cell 16 at j = 2756: u = 27811 + 2756*131072 = 361262243, B = 208087052050, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 208087052050 = 1 ∧ iter 152 1872783468449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208087052050 ↔ P 1872783468449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 4756559456. -/
theorem cell16_meet : iter 53 208087052050 = iter 53 1872783468449 := by
  decide +kernel
/-- Cell 17 at j = 2756: u = 224419 + 2756*262144 = 722693283, B = 416271331090, arrivals 183/153. -/
theorem cell17_arrivals :
    iter 183 416271331090 = 1 ∧ iter 153 3746441979809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416271331090 ↔ P 3746441979809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 416271331090 = iter 182 3746441979809 := by
  decide +kernel
/-- Cell 18 at j = 2756: u = 93347 + 2756*524288 = 1445031075, B = 832337899282, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 832337899282 = 1 ∧ iter 173 7491041093537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832337899282 ↔ P 7491041093537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 29361116. -/
theorem cell18_meet : iter 56 832337899282 = iter 56 7491041093537 := by
  decide +kernel
/-- Cell 28 at j = 2756: u = 409824419 + 2756*452984832 = 1248836021411, B = 719329548332818, arrivals 208/216. -/
theorem cell28_arrivals :
    iter 208 719329548332818 = 1 ∧ iter 216 6473965934995361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719329548332818 ↔ P 6473965934995361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 2. -/
theorem cell28_meet : iter 215 719329548332818 = iter 215 6473965934995361 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2756: [0, 1, 3, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3174994 ≠ iter k 28574945 ∧
    iter k 6350482 ≠ iter k 57154337 ∧
    iter k 25405714 ≠ iter k 228651425 ∧
    iter k 1625943826 ≠ iter k 14633494433 ∧
    iter k 3251203858 ≠ iter k 29260834721 ∧
    iter k 6502903570 ≠ iter k 58526132129 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2756

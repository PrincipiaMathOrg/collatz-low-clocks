set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2370.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2370, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2370 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2370.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2370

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










/-- Cell 0 at j = 2370: u = 0 + 2370*2 = 4740, B = 2730322, arrivals 299/77. -/
theorem cell0_arrivals :
    iter 299 2730322 = 1 ∧ iter 77 24572897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2730322 ↔ P 24572897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 298, value 2. -/
theorem cell0_meet : iter 298 2730322 = iter 298 24572897 := by
  decide +kernel
/-- Cell 1 at j = 2370: u = 1 + 2370*4 = 9481, B = 5461138, arrivals 151/151. -/
theorem cell1_arrivals :
    iter 151 5461138 = 1 ∧ iter 151 49150241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5461138 ↔ P 49150241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 922610. -/
theorem cell1_meet : iter 20 5461138 = iter 20 49150241 := by
  decide +kernel
/-- Cell 2 at j = 2370: u = 7 + 2370*8 = 18967, B = 10925074, arrivals 171/171. -/
theorem cell2_arrivals :
    iter 171 10925074 = 1 ∧ iter 171 98325665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10925074 ↔ P 98325665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 27749. -/
theorem cell2_meet : iter 53 10925074 = iter 53 98325665 := by
  decide +kernel
/-- Cell 3 at j = 2370: u = 11 + 2370*16 = 37931, B = 21848338, arrivals 129/153. -/
theorem cell3_arrivals :
    iter 129 21848338 = 1 ∧ iter 153 196635041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21848338 ↔ P 196635041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 21848338 = iter 152 196635041 := by
  decide +kernel
/-- Cell 4 at j = 2370: u = 19 + 2370*32 = 75859, B = 43694866, arrivals 135/162. -/
theorem cell4_arrivals :
    iter 135 43694866 = 1 ∧ iter 162 393253793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43694866 ↔ P 393253793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43694866 ≠ iter k 393253793 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2370: u = 3 + 2370*64 = 151683, B = 87369490, arrivals 131/131. -/
theorem cell5_arrivals :
    iter 131 87369490 = 1 ∧ iter 131 786325409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87369490 ↔ P 786325409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 7881023. -/
theorem cell5_meet : iter 32 87369490 = iter 32 786325409 := by
  decide +kernel
/-- Cell 6 at j = 2370: u = 99 + 2370*128 = 303459, B = 174792466, arrivals 156/194. -/
theorem cell6_arrivals :
    iter 156 174792466 = 1 ∧ iter 194 1573132193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174792466 ↔ P 1573132193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 193, value 2. -/
theorem cell6_meet : iter 193 174792466 = iter 193 1573132193 := by
  decide +kernel
/-- Cell 7 at j = 2370: u = 35 + 2370*256 = 606755, B = 349490962, arrivals 111/84. -/
theorem cell7_arrivals :
    iter 111 349490962 = 1 ∧ iter 84 3145418657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349490962 ↔ P 3145418657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 349490962 ≠ iter k 3145418657 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2370: u = 419 + 2370*512 = 1213859, B = 699182866, arrivals 112/82. -/
theorem cell8_arrivals :
    iter 112 699182866 = 1 ∧ iter 82 6292645793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699182866 ↔ P 6292645793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 111, value 2. -/
theorem cell8_meet : iter 111 699182866 = iter 111 6292645793 := by
  decide +kernel
/-- Cell 9 at j = 2370: u = 675 + 2370*1024 = 2427555, B = 1398271762, arrivals 205/135. -/
theorem cell9_arrivals :
    iter 205 1398271762 = 1 ∧ iter 135 12584445857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1398271762 ↔ P 12584445857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 204, value 2. -/
theorem cell9_meet : iter 204 1398271762 = iter 204 12584445857 := by
  decide +kernel
/-- Cell 10 at j = 2370: u = 163 + 2370*2048 = 4853923, B = 2795859730, arrivals 87/171. -/
theorem cell10_arrivals :
    iter 87 2795859730 = 1 ∧ iter 171 25162737569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2795859730 ↔ P 25162737569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2795859730 = iter 170 25162737569 := by
  decide +kernel
/-- Cell 11 at j = 2370: u = 1187 + 2370*4096 = 9708707, B = 5592215314, arrivals 169/199. -/
theorem cell11_arrivals :
    iter 169 5592215314 = 1 ∧ iter 199 50329937825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5592215314 ↔ P 50329937825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 5592215314 = iter 198 50329937825 := by
  decide +kernel
/-- Cell 12 at j = 2370: u = 7331 + 2370*8192 = 19422371, B = 11187285778, arrivals 116/181. -/
theorem cell12_arrivals :
    iter 116 11187285778 = 1 ∧ iter 181 100685572001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11187285778 ↔ P 100685572001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11187285778 ≠ iter k 100685572001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2370: u = 3235 + 2370*16384 = 38833315, B = 22367989522, arrivals 182/182. -/
theorem cell13_arrivals :
    iter 182 22367989522 = 1 ∧ iter 182 201311905697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22367989522 ↔ P 201311905697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 5610962. -/
theorem cell13_meet : iter 50 22367989522 = iter 50 201311905697 := by
  decide +kernel
/-- Cell 14 at j = 2370: u = 11427 + 2370*32768 = 77671587, B = 44738834194, arrivals 140/210. -/
theorem cell14_arrivals :
    iter 140 44738834194 = 1 ∧ iter 210 402649507745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44738834194 ↔ P 402649507745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 209, value 2. -/
theorem cell14_meet : iter 209 44738834194 = iter 209 402649507745 := by
  decide +kernel
/-- Cell 16 at j = 2370: u = 27811 + 2370*131072 = 310668451, B = 178945027858, arrivals 193/120. -/
theorem cell16_arrivals :
    iter 193 178945027858 = 1 ∧ iter 120 1610505250721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178945027858 ↔ P 1610505250721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 178945027858 ≠ iter k 1610505250721 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2370: u = 224419 + 2370*262144 = 621505699, B = 357987282706, arrivals 159/251. -/
theorem cell17_arrivals :
    iter 159 357987282706 = 1 ∧ iter 251 3221885544353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357987282706 ↔ P 3221885544353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 250, value 2. -/
theorem cell17_meet : iter 250 357987282706 = iter 250 3221885544353 := by
  decide +kernel
/-- Cell 18 at j = 2370: u = 93347 + 2370*524288 = 1242655907, B = 715769802514, arrivals 187/149. -/
theorem cell18_arrivals :
    iter 187 715769802514 = 1 ∧ iter 149 6441928222625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715769802514 ↔ P 6441928222625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 715769802514 = iter 186 6441928222625 := by
  decide +kernel
/-- Cell 28 at j = 2370: u = 409824419 + 2370*452984832 = 1073983876259, B = 618614712725266, arrivals 233/165. -/
theorem cell28_arrivals :
    iter 233 618614712725266 = 1 ∧ iter 165 5567532414527393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618614712725266 ↔ P 5567532414527393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 618614712725266 = iter 232 5567532414527393 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2370: [4, 7, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 43694866 ≠ iter k 393253793 ∧
    iter k 349490962 ≠ iter k 3145418657 ∧
    iter k 11187285778 ≠ iter k 100685572001 ∧
    iter k 178945027858 ≠ iter k 1610505250721 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2370

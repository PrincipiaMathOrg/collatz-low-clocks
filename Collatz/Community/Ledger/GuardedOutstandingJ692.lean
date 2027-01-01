set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 692.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 692, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 692 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 692.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ692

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










/-- Cell 0 at j = 692: u = 0 + 692*2 = 1384, B = 797266, arrivals 88/153. -/
theorem cell0_arrivals :
    iter 88 797266 = 1 ∧ iter 153 7175393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797266 ↔ P 7175393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 797266 ≠ iter k 7175393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 692: u = 1 + 692*4 = 2769, B = 1595026, arrivals 70/89. -/
theorem cell1_arrivals :
    iter 70 1595026 = 1 ∧ iter 89 14355233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1595026 ↔ P 14355233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1595026 ≠ iter k 14355233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 692: u = 7 + 692*8 = 5543, B = 3192850, arrivals 128/128. -/
theorem cell2_arrivals :
    iter 128 3192850 = 1 ∧ iter 128 28735649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3192850 ↔ P 28735649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 26, value 75854. -/
theorem cell2_meet : iter 26 3192850 = iter 26 28735649 := by
  decide +kernel
/-- Cell 3 at j = 692: u = 11 + 692*16 = 11083, B = 6383890, arrivals 156/156. -/
theorem cell3_arrivals :
    iter 156 6383890 = 1 ∧ iter 156 57455009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6383890 ↔ P 57455009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 546608. -/
theorem cell3_meet : iter 40 6383890 = iter 40 57455009 := by
  decide +kernel
/-- Cell 4 at j = 692: u = 19 + 692*32 = 22163, B = 12765970, arrivals 111/130. -/
theorem cell4_arrivals :
    iter 111 12765970 = 1 ∧ iter 130 114893729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12765970 ↔ P 114893729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12765970 ≠ iter k 114893729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 692: u = 3 + 692*64 = 44291, B = 25511698, arrivals 104/104. -/
theorem cell5_arrivals :
    iter 104 25511698 = 1 ∧ iter 104 229605281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25511698 ↔ P 229605281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 49, value 115193. -/
theorem cell5_meet : iter 49 25511698 = iter 49 229605281 := by
  decide +kernel
/-- Cell 6 at j = 692: u = 99 + 692*128 = 88675, B = 51076882, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 51076882 = 1 ∧ iter 102 459691937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51076882 ↔ P 459691937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 191972. -/
theorem cell6_meet : iter 35 51076882 = iter 35 459691937 := by
  decide +kernel
/-- Cell 7 at j = 692: u = 35 + 692*256 = 177187, B = 102059794, arrivals 57/57. -/
theorem cell7_arrivals :
    iter 57 102059794 = 1 ∧ iter 57 918538145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102059794 ↔ P 918538145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10217504. -/
theorem cell7_meet : iter 16 102059794 = iter 16 918538145 := by
  decide +kernel
/-- Cell 8 at j = 692: u = 419 + 692*512 = 354723, B = 204320530, arrivals 180/161. -/
theorem cell8_arrivals :
    iter 180 204320530 = 1 ∧ iter 161 1838884769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204320530 ↔ P 1838884769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 204320530 ≠ iter k 1838884769 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 692: u = 675 + 692*1024 = 709283, B = 408547090, arrivals 181/181. -/
theorem cell9_arrivals :
    iter 181 408547090 = 1 ∧ iter 181 3676923809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408547090 ↔ P 3676923809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 10919207. -/
theorem cell9_meet : iter 29 408547090 = iter 29 3676923809 := by
  decide +kernel
/-- Cell 10 at j = 692: u = 163 + 692*2048 = 1417379, B = 816410386, arrivals 136/182. -/
theorem cell10_arrivals :
    iter 136 816410386 = 1 ∧ iter 182 7347693473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816410386 ↔ P 7347693473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 181, value 2. -/
theorem cell10_meet : iter 181 816410386 = iter 181 7347693473 := by
  decide +kernel
/-- Cell 11 at j = 692: u = 1187 + 692*4096 = 2835619, B = 1633316626, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 1633316626 = 1 ∧ iter 145 14699849633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1633316626 ↔ P 14699849633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 17245838. -/
theorem cell11_meet : iter 24 1633316626 = iter 24 14699849633 := by
  decide +kernel
/-- Cell 12 at j = 692: u = 7331 + 692*8192 = 5676195, B = 3269488402, arrivals 138/165. -/
theorem cell12_arrivals :
    iter 138 3269488402 = 1 ∧ iter 165 29425395617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3269488402 ↔ P 29425395617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3269488402 ≠ iter k 29425395617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 692: u = 3235 + 692*16384 = 11340963, B = 6532394770, arrivals 185/185. -/
theorem cell13_arrivals :
    iter 185 6532394770 = 1 ∧ iter 185 58791552929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6532394770 ↔ P 58791552929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 259238. -/
theorem cell13_meet : iter 59 6532394770 = iter 59 58791552929 := by
  decide +kernel
/-- Cell 14 at j = 692: u = 11427 + 692*32768 = 22686883, B = 13067644690, arrivals 140/167. -/
theorem cell14_arrivals :
    iter 140 13067644690 = 1 ∧ iter 167 117608802209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13067644690 ↔ P 117608802209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13067644690 ≠ iter k 117608802209 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 692: u = 27811 + 692*131072 = 90729635, B = 52260269842, arrivals 196/142. -/
theorem cell16_arrivals :
    iter 196 52260269842 = 1 ∧ iter 142 470342428577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52260269842 ↔ P 470342428577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 195, value 2. -/
theorem cell16_meet : iter 195 52260269842 = iter 195 470342428577 := by
  decide +kernel
/-- Cell 17 at j = 692: u = 224419 + 692*262144 = 181628067, B = 104617766674, arrivals 113/143. -/
theorem cell17_arrivals :
    iter 113 104617766674 = 1 ∧ iter 143 941559900065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104617766674 ↔ P 941559900065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 2. -/
theorem cell17_meet : iter 142 104617766674 = iter 142 941559900065 := by
  decide +kernel
/-- Cell 18 at j = 692: u = 93347 + 692*524288 = 362900643, B = 209030770450, arrivals 117/190. -/
theorem cell18_arrivals :
    iter 117 209030770450 = 1 ∧ iter 190 1881276934049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209030770450 ↔ P 1881276934049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 209030770450 ≠ iter k 1881276934049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 692: u = 409824419 + 692*452984832 = 313875328163, B = 180792189021970, arrivals 122/122. -/
theorem cell28_arrivals :
    iter 122 180792189021970 = 1 ∧ iter 122 1627129701197729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180792189021970 ↔ P 1627129701197729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 22675663190. -/
theorem cell28_meet : iter 51 180792189021970 = iter 51 1627129701197729 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 692: [0, 1, 4, 8, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 797266 ≠ iter k 7175393 ∧
    iter k 1595026 ≠ iter k 14355233 ∧
    iter k 12765970 ≠ iter k 114893729 ∧
    iter k 204320530 ≠ iter k 1838884769 ∧
    iter k 3269488402 ≠ iter k 29425395617 ∧
    iter k 13067644690 ≠ iter k 117608802209 ∧
    iter k 209030770450 ≠ iter k 1881276934049 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ692

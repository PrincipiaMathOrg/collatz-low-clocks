set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3159.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3159, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3159 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3159.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3159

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










/-- Cell 0 at j = 3159: u = 0 + 3159*2 = 6318, B = 3639250, arrivals 198/106. -/
theorem cell0_arrivals :
    iter 198 3639250 = 1 ∧ iter 106 32753249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3639250 ↔ P 32753249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 197, value 2. -/
theorem cell0_meet : iter 197 3639250 = iter 197 32753249 := by
  decide +kernel
/-- Cell 1 at j = 3159: u = 1 + 3159*4 = 12637, B = 7278994, arrivals 153/80. -/
theorem cell1_arrivals :
    iter 153 7278994 = 1 ∧ iter 80 65510945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7278994 ↔ P 65510945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7278994 ≠ iter k 65510945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3159: u = 7 + 3159*8 = 25279, B = 14560786, arrivals 78/154. -/
theorem cell2_arrivals :
    iter 78 14560786 = 1 ∧ iter 154 131047073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14560786 ↔ P 131047073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14560786 = iter 153 131047073 := by
  decide +kernel
/-- Cell 3 at j = 3159: u = 11 + 3159*16 = 50555, B = 29119762, arrivals 231/155. -/
theorem cell3_arrivals :
    iter 231 29119762 = 1 ∧ iter 155 262077857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29119762 ↔ P 262077857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 230, value 2. -/
theorem cell3_meet : iter 230 29119762 = iter 230 262077857 := by
  decide +kernel
/-- Cell 4 at j = 3159: u = 19 + 3159*32 = 101107, B = 58237714, arrivals 80/118. -/
theorem cell4_arrivals :
    iter 80 58237714 = 1 ∧ iter 118 524139425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58237714 ↔ P 524139425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 58237714 = iter 117 524139425 := by
  decide +kernel
/-- Cell 5 at j = 3159: u = 3 + 3159*64 = 202179, B = 116455186, arrivals 195/195. -/
theorem cell5_arrivals :
    iter 195 116455186 = 1 ∧ iter 195 1048096673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116455186 ↔ P 1048096673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 6224978. -/
theorem cell5_meet : iter 28 116455186 = iter 28 1048096673 := by
  decide +kernel
/-- Cell 6 at j = 3159: u = 99 + 3159*128 = 404451, B = 232963858, arrivals 166/158. -/
theorem cell6_arrivals :
    iter 166 232963858 = 1 ∧ iter 158 2096674721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232963858 ↔ P 2096674721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 232963858 = iter 165 2096674721 := by
  decide +kernel
/-- Cell 7 at j = 3159: u = 35 + 3159*256 = 808739, B = 465833746, arrivals 205/197. -/
theorem cell7_arrivals :
    iter 205 465833746 = 1 ∧ iter 197 4192503713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465833746 ↔ P 4192503713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 204, value 2. -/
theorem cell7_meet : iter 204 465833746 = iter 204 4192503713 := by
  decide +kernel
/-- Cell 8 at j = 3159: u = 419 + 3159*512 = 1617827, B = 931868434, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 931868434 = 1 ∧ iter 160 8386815905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931868434 ↔ P 8386815905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 1556624. -/
theorem cell8_meet : iter 33 931868434 = iter 33 8386815905 := by
  decide +kernel
/-- Cell 9 at j = 3159: u = 675 + 3159*1024 = 3235491, B = 1863642898, arrivals 199/199. -/
theorem cell9_arrivals :
    iter 199 1863642898 = 1 ∧ iter 199 16772786081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1863642898 ↔ P 16772786081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 33206294. -/
theorem cell9_meet : iter 28 1863642898 = iter 28 16772786081 := by
  decide +kernel
/-- Cell 10 at j = 3159: u = 163 + 3159*2048 = 6469795, B = 3726602002, arrivals 86/124. -/
theorem cell10_arrivals :
    iter 86 3726602002 = 1 ∧ iter 124 33539418017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3726602002 ↔ P 33539418017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 2. -/
theorem cell10_meet : iter 123 3726602002 = iter 123 33539418017 := by
  decide +kernel
/-- Cell 11 at j = 3159: u = 1187 + 3159*4096 = 12940451, B = 7453699858, arrivals 209/209. -/
theorem cell11_arrivals :
    iter 209 7453699858 = 1 ∧ iter 209 67083298721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7453699858 ↔ P 67083298721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 109, value 6014. -/
theorem cell11_meet : iter 109 7453699858 = iter 109 67083298721 := by
  decide +kernel
/-- Cell 12 at j = 3159: u = 7331 + 3159*8192 = 25885859, B = 14910254866, arrivals 164/175. -/
theorem cell12_arrivals :
    iter 164 14910254866 = 1 ∧ iter 175 134192293793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14910254866 ↔ P 134192293793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14910254866 ≠ iter k 134192293793 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3159: u = 3235 + 3159*16384 = 51760291, B = 29813927698, arrivals 241/241. -/
theorem cell13_arrivals :
    iter 241 29813927698 = 1 ∧ iter 241 268325349281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29813927698 ↔ P 268325349281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 42593870. -/
theorem cell13_meet : iter 57 29813927698 = iter 57 268325349281 := by
  decide +kernel
/-- Cell 14 at j = 3159: u = 11427 + 3159*32768 = 103525539, B = 59630710546, arrivals 242/242. -/
theorem cell14_arrivals :
    iter 242 59630710546 = 1 ∧ iter 242 536676394913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59630710546 ↔ P 536676394913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 89, value 284615. -/
theorem cell14_meet : iter 89 59630710546 = iter 89 536676394913 := by
  decide +kernel
/-- Cell 16 at j = 3159: u = 27811 + 3159*131072 = 414084259, B = 238512533266, arrivals 168/176. -/
theorem cell16_arrivals :
    iter 168 238512533266 = 1 ∧ iter 176 2146612799393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238512533266 ↔ P 2146612799393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 238512533266 = iter 175 2146612799393 := by
  decide +kernel
/-- Cell 17 at j = 3159: u = 224419 + 3159*262144 = 828337315, B = 477122293522, arrivals 150/177. -/
theorem cell17_arrivals :
    iter 150 477122293522 = 1 ∧ iter 177 4294100641697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477122293522 ↔ P 4294100641697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 477122293522 ≠ iter k 4294100641697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3159: u = 93347 + 3159*524288 = 1656319139, B = 954039824146, arrivals 208/246. -/
theorem cell18_arrivals :
    iter 208 954039824146 = 1 ∧ iter 246 8586358417313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954039824146 ↔ P 8586358417313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 245, value 2. -/
theorem cell18_meet : iter 245 954039824146 = iter 245 8586358417313 := by
  decide +kernel
/-- Cell 28 at j = 3159: u = 409824419 + 3159*452984832 = 1431388908707, B = 824480011415314, arrivals 259/259. -/
theorem cell28_arrivals :
    iter 259 824480011415314 = 1 ∧ iter 259 7420320102737825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824480011415314 ↔ P 7420320102737825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 653650213907. -/
theorem cell28_meet : iter 42 824480011415314 = iter 42 7420320102737825 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3159: [1, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7278994 ≠ iter k 65510945 ∧
    iter k 14910254866 ≠ iter k 134192293793 ∧
    iter k 477122293522 ≠ iter k 4294100641697 :=
  ⟨cell1_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3159

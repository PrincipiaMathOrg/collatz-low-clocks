set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2989.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2989, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2989 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2989.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2989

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










/-- Cell 0 at j = 2989: u = 0 + 2989*2 = 5978, B = 3443410, arrivals 182/152. -/
theorem cell0_arrivals :
    iter 182 3443410 = 1 ∧ iter 152 30990689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3443410 ↔ P 30990689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 181, value 2. -/
theorem cell0_meet : iter 181 3443410 = iter 181 30990689 := by
  decide +kernel
/-- Cell 1 at j = 2989: u = 1 + 2989*4 = 11957, B = 6887314, arrivals 72/153. -/
theorem cell1_arrivals :
    iter 72 6887314 = 1 ∧ iter 153 61985825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6887314 ↔ P 61985825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6887314 ≠ iter k 61985825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2989: u = 7 + 2989*8 = 23919, B = 13777426, arrivals 81/89. -/
theorem cell2_arrivals :
    iter 81 13777426 = 1 ∧ iter 89 123996833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13777426 ↔ P 123996833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 88, value 2. -/
theorem cell2_meet : iter 88 13777426 = iter 88 123996833 := by
  decide +kernel
/-- Cell 3 at j = 2989: u = 11 + 2989*16 = 47835, B = 27553042, arrivals 93/90. -/
theorem cell3_arrivals :
    iter 93 27553042 = 1 ∧ iter 90 247977377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27553042 ↔ P 247977377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27553042 ≠ iter k 247977377 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2989: u = 19 + 2989*32 = 95667, B = 55104274, arrivals 59/91. -/
theorem cell4_arrivals :
    iter 59 55104274 = 1 ∧ iter 91 495938465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55104274 ↔ P 495938465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 90, value 2. -/
theorem cell4_meet : iter 90 55104274 = iter 90 495938465 := by
  decide +kernel
/-- Cell 5 at j = 2989: u = 3 + 2989*64 = 191299, B = 110188306, arrivals 149/157. -/
theorem cell5_arrivals :
    iter 149 110188306 = 1 ∧ iter 157 991694753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110188306 ↔ P 991694753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 110188306 = iter 156 991694753 := by
  decide +kernel
/-- Cell 6 at j = 2989: u = 99 + 2989*128 = 382691, B = 220430098, arrivals 150/131. -/
theorem cell6_arrivals :
    iter 150 220430098 = 1 ∧ iter 131 1983870881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220430098 ↔ P 1983870881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 220430098 ≠ iter k 1983870881 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2989: u = 35 + 2989*256 = 765219, B = 440766226, arrivals 189/170. -/
theorem cell7_arrivals :
    iter 189 440766226 = 1 ∧ iter 170 3966896033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440766226 ↔ P 3966896033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 440766226 ≠ iter k 3966896033 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2989: u = 419 + 2989*512 = 1530787, B = 881733394, arrivals 190/190. -/
theorem cell8_arrivals :
    iter 190 881733394 = 1 ∧ iter 190 7935600545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881733394 ↔ P 7935600545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 3313973. -/
theorem cell8_meet : iter 35 881733394 = iter 35 7935600545 := by
  decide +kernel
/-- Cell 9 at j = 2989: u = 675 + 2989*1024 = 3061411, B = 1763372818, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1763372818 = 1 ∧ iter 153 15870355361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1763372818 ↔ P 15870355361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 262127. -/
theorem cell9_meet : iter 46 1763372818 = iter 46 15870355361 := by
  decide +kernel
/-- Cell 10 at j = 2989: u = 163 + 2989*2048 = 6121635, B = 3526061842, arrivals 162/173. -/
theorem cell10_arrivals :
    iter 162 3526061842 = 1 ∧ iter 173 31734556577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3526061842 ↔ P 31734556577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3526061842 ≠ iter k 31734556577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2989: u = 1187 + 2989*4096 = 12244131, B = 7052619538, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 7052619538 = 1 ∧ iter 163 63473575841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7052619538 ↔ P 63473575841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 114, value 43193. -/
theorem cell11_meet : iter 114 7052619538 = iter 114 63473575841 := by
  decide +kernel
/-- Cell 12 at j = 2989: u = 7331 + 2989*8192 = 24493219, B = 14108094226, arrivals 156/167. -/
theorem cell12_arrivals :
    iter 156 14108094226 = 1 ∧ iter 167 126972848033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14108094226 ↔ P 126972848033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14108094226 ≠ iter k 126972848033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2989: u = 3235 + 2989*16384 = 48975011, B = 28209606418, arrivals 157/165. -/
theorem cell13_arrivals :
    iter 157 28209606418 = 1 ∧ iter 165 253886457761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28209606418 ↔ P 253886457761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 28209606418 = iter 164 253886457761 := by
  decide +kernel
/-- Cell 14 at j = 2989: u = 11427 + 2989*32768 = 97954979, B = 56422067986, arrivals 150/166. -/
theorem cell14_arrivals :
    iter 150 56422067986 = 1 ∧ iter 166 507798611873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56422067986 ↔ P 507798611873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 56422067986 = iter 165 507798611873 := by
  decide +kernel
/-- Cell 16 at j = 2989: u = 27811 + 2989*131072 = 391802019, B = 225677963026, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 225677963026 = 1 ∧ iter 168 2031101667233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225677963026 ↔ P 2031101667233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 119, value 43193. -/
theorem cell16_meet : iter 119 225677963026 = iter 119 2031101667233 := by
  decide +kernel
/-- Cell 17 at j = 2989: u = 224419 + 2989*262144 = 783772835, B = 451453153042, arrivals 142/142. -/
theorem cell17_arrivals :
    iter 142 451453153042 = 1 ∧ iter 142 4063078377377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451453153042 ↔ P 4063078377377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 57, value 23887838. -/
theorem cell17_meet : iter 57 451453153042 = iter 57 4063078377377 := by
  decide +kernel
/-- Cell 18 at j = 2989: u = 93347 + 2989*524288 = 1567190179, B = 902701543186, arrivals 200/170. -/
theorem cell18_arrivals :
    iter 200 902701543186 = 1 ∧ iter 170 8124313888673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902701543186 ↔ P 8124313888673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 902701543186 = iter 199 8124313888673 := by
  decide +kernel
/-- Cell 28 at j = 2989: u = 409824419 + 2989*452984832 = 1354381487267, B = 780123736665874, arrivals 297/205. -/
theorem cell28_arrivals :
    iter 297 780123736665874 = 1 ∧ iter 205 7021113629992865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780123736665874 ↔ P 7021113629992865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 296, value 2. -/
theorem cell28_meet : iter 296 780123736665874 = iter 296 7021113629992865 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2989: [1, 3, 6, 7, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6887314 ≠ iter k 61985825 ∧
    iter k 27553042 ≠ iter k 247977377 ∧
    iter k 220430098 ≠ iter k 1983870881 ∧
    iter k 440766226 ≠ iter k 3966896033 ∧
    iter k 3526061842 ≠ iter k 31734556577 ∧
    iter k 14108094226 ≠ iter k 126972848033 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2989

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 768.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 768, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 768 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 768.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ768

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










/-- Cell 0 at j = 768: u = 0 + 768*2 = 1536, B = 884818, arrivals 115/169. -/
theorem cell0_arrivals :
    iter 115 884818 = 1 ∧ iter 169 7963361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884818 ↔ P 7963361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 884818 = iter 168 7963361 := by
  decide +kernel
/-- Cell 1 at j = 768: u = 1 + 768*4 = 3073, B = 1770130, arrivals 189/143. -/
theorem cell1_arrivals :
    iter 189 1770130 = 1 ∧ iter 143 15931169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1770130 ↔ P 15931169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 188, value 2. -/
theorem cell1_meet : iter 188 1770130 = iter 188 15931169 := by
  decide +kernel
/-- Cell 2 at j = 768: u = 7 + 768*8 = 6151, B = 3543058, arrivals 68/171. -/
theorem cell2_arrivals :
    iter 68 3543058 = 1 ∧ iter 171 31887521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3543058 ↔ P 31887521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3543058 ≠ iter k 31887521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 768: u = 11 + 768*16 = 12299, B = 7084306, arrivals 229/99. -/
theorem cell3_arrivals :
    iter 229 7084306 = 1 ∧ iter 99 63758753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7084306 ↔ P 63758753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 228, value 2. -/
theorem cell3_meet : iter 228 7084306 = iter 228 63758753 := by
  decide +kernel
/-- Cell 4 at j = 768: u = 19 + 768*32 = 24595, B = 14166802, arrivals 54/146. -/
theorem cell4_arrivals :
    iter 54 14166802 = 1 ∧ iter 146 127501217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14166802 ↔ P 127501217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 14166802 = iter 145 127501217 := by
  decide +kernel
/-- Cell 5 at j = 768: u = 3 + 768*64 = 49155, B = 28313362, arrivals 147/55. -/
theorem cell5_arrivals :
    iter 147 28313362 = 1 ∧ iter 55 254820257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28313362 ↔ P 254820257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 28313362 = iter 146 254820257 := by
  decide +kernel
/-- Cell 6 at j = 768: u = 99 + 768*128 = 98403, B = 56680210, arrivals 118/175. -/
theorem cell6_arrivals :
    iter 118 56680210 = 1 ∧ iter 175 510121889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56680210 ↔ P 510121889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 56680210 ≠ iter k 510121889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 768: u = 35 + 768*256 = 196643, B = 113266450, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 113266450 = 1 ∧ iter 111 1019398049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113266450 ↔ P 1019398049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11339435. -/
theorem cell7_meet : iter 16 113266450 = iter 16 1019398049 := by
  decide +kernel
/-- Cell 8 at j = 768: u = 419 + 768*512 = 393635, B = 226733842, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 226733842 = 1 ∧ iter 104 2040604577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226733842 ↔ P 2040604577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 17024240. -/
theorem cell8_meet : iter 18 226733842 = iter 18 2040604577 := by
  decide +kernel
/-- Cell 9 at j = 768: u = 675 + 768*1024 = 787107, B = 453373714, arrivals 105/159. -/
theorem cell9_arrivals :
    iter 105 453373714 = 1 ∧ iter 159 4080363425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453373714 ↔ P 4080363425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 158, value 2. -/
theorem cell9_meet : iter 158 453373714 = iter 158 4080363425 := by
  decide +kernel
/-- Cell 10 at j = 768: u = 163 + 768*2048 = 1573027, B = 906063634, arrivals 76/171. -/
theorem cell10_arrivals :
    iter 76 906063634 = 1 ∧ iter 171 8154572705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906063634 ↔ P 8154572705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 906063634 ≠ iter k 8154572705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 768: u = 1187 + 768*4096 = 3146915, B = 1812623122, arrivals 161/161. -/
theorem cell11_arrivals :
    iter 161 1812623122 = 1 ∧ iter 161 16313608097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1812623122 ↔ P 16313608097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 126, value 659. -/
theorem cell11_meet : iter 126 1812623122 = iter 126 16313608097 := by
  decide +kernel
/-- Cell 12 at j = 768: u = 7331 + 768*8192 = 6298787, B = 3628101394, arrivals 124/257. -/
theorem cell12_arrivals :
    iter 124 3628101394 = 1 ∧ iter 257 32652912545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3628101394 ↔ P 32652912545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3628101394 ≠ iter k 32652912545 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 768: u = 3235 + 768*16384 = 12586147, B = 7249620754, arrivals 177/201. -/
theorem cell13_arrivals :
    iter 177 7249620754 = 1 ∧ iter 201 65246586785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7249620754 ↔ P 65246586785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 7249620754 = iter 200 65246586785 := by
  decide +kernel
/-- Cell 14 at j = 768: u = 11427 + 768*32768 = 25177251, B = 14502096658, arrivals 183/183. -/
theorem cell14_arrivals :
    iter 183 14502096658 = 1 ∧ iter 183 130518869921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14502096658 ↔ P 130518869921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 101, value 1370. -/
theorem cell14_meet : iter 101 14502096658 = iter 101 130518869921 := by
  decide +kernel
/-- Cell 16 at j = 768: u = 27811 + 768*131072 = 100691107, B = 57998077714, arrivals 204/204. -/
theorem cell16_arrivals :
    iter 204 57998077714 = 1 ∧ iter 204 521982699425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57998077714 ↔ P 521982699425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 261876446. -/
theorem cell16_meet : iter 49 57998077714 = iter 49 521982699425 := by
  decide +kernel
/-- Cell 17 at j = 768: u = 224419 + 768*262144 = 201551011, B = 116093382418, arrivals 129/129. -/
theorem cell17_arrivals :
    iter 129 116093382418 = 1 ∧ iter 129 1044840441761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116093382418 ↔ P 1044840441761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 82, value 10811. -/
theorem cell17_meet : iter 82 116093382418 = iter 82 1044840441761 := by
  decide +kernel
/-- Cell 18 at j = 768: u = 93347 + 768*524288 = 402746531, B = 231982001938, arrivals 160/168. -/
theorem cell18_arrivals :
    iter 160 231982001938 = 1 ∧ iter 168 2087838017441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231982001938 ↔ P 2087838017441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 167, value 2. -/
theorem cell18_meet : iter 167 231982001938 = iter 167 2087838017441 := by
  decide +kernel
/-- Cell 28 at j = 768: u = 409824419 + 768*452984832 = 348302175395, B = 200622053027602, arrivals 222/219. -/
theorem cell28_arrivals :
    iter 222 200622053027602 = 1 ∧ iter 219 1805598477248417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200622053027602 ↔ P 1805598477248417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 200622053027602 ≠ iter k 1805598477248417 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 768: [2, 6, 10, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3543058 ≠ iter k 31887521 ∧
    iter k 56680210 ≠ iter k 510121889 ∧
    iter k 906063634 ≠ iter k 8154572705 ∧
    iter k 3628101394 ≠ iter k 32652912545 ∧
    iter k 200622053027602 ≠ iter k 1805598477248417 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ768

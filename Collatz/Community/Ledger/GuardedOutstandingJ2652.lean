set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2652.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2652, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2652 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2652.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2652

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










/-- Cell 0 at j = 2652: u = 0 + 2652*2 = 5304, B = 3055186, arrivals 74/120. -/
theorem cell0_arrivals :
    iter 74 3055186 = 1 ∧ iter 120 27496673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3055186 ↔ P 27496673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 3055186 = iter 119 27496673 := by
  decide +kernel
/-- Cell 1 at j = 2652: u = 1 + 2652*4 = 10609, B = 6110866, arrivals 75/110. -/
theorem cell1_arrivals :
    iter 75 6110866 = 1 ∧ iter 110 54997793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6110866 ↔ P 54997793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6110866 ≠ iter k 54997793 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2652: u = 7 + 2652*8 = 21223, B = 12224530, arrivals 76/84. -/
theorem cell2_arrivals :
    iter 76 12224530 = 1 ∧ iter 84 110020769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12224530 ↔ P 110020769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 83, value 2. -/
theorem cell2_meet : iter 83 12224530 = iter 83 110020769 := by
  decide +kernel
/-- Cell 3 at j = 2652: u = 11 + 2652*16 = 42443, B = 24447250, arrivals 188/150. -/
theorem cell3_arrivals :
    iter 188 24447250 = 1 ∧ iter 150 220025249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24447250 ↔ P 220025249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 187, value 2. -/
theorem cell3_meet : iter 187 24447250 = iter 187 220025249 := by
  decide +kernel
/-- Cell 4 at j = 2652: u = 19 + 2652*32 = 84883, B = 48892690, arrivals 94/143. -/
theorem cell4_arrivals :
    iter 94 48892690 = 1 ∧ iter 143 440034209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48892690 ↔ P 440034209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48892690 ≠ iter k 440034209 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2652: u = 3 + 2652*64 = 169731, B = 97765138, arrivals 136/95. -/
theorem cell5_arrivals :
    iter 136 97765138 = 1 ∧ iter 95 879886241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97765138 ↔ P 879886241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97765138 ≠ iter k 879886241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2652: u = 99 + 2652*128 = 339555, B = 195583762, arrivals 134/88. -/
theorem cell6_arrivals :
    iter 134 195583762 = 1 ∧ iter 88 1760253857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195583762 ↔ P 1760253857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 195583762 = iter 133 1760253857 := by
  decide +kernel
/-- Cell 7 at j = 2652: u = 35 + 2652*256 = 678947, B = 391073554, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 391073554 = 1 ∧ iter 154 3519661985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391073554 ↔ P 3519661985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39151514. -/
theorem cell7_meet : iter 16 391073554 = iter 16 3519661985 := by
  decide +kernel
/-- Cell 8 at j = 2652: u = 419 + 2652*512 = 1358243, B = 782348050, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 782348050 = 1 ∧ iter 98 7041132449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782348050 ↔ P 7041132449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 49, value 130835. -/
theorem cell8_meet : iter 49 782348050 = iter 49 7041132449 := by
  decide +kernel
/-- Cell 9 at j = 2652: u = 675 + 2652*1024 = 2716323, B = 1564602130, arrivals 148/99. -/
theorem cell9_arrivals :
    iter 148 1564602130 = 1 ∧ iter 99 14081419169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1564602130 ↔ P 14081419169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1564602130 ≠ iter k 14081419169 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2652: u = 163 + 2652*2048 = 5431459, B = 3128520466, arrivals 130/157. -/
theorem cell10_arrivals :
    iter 130 3128520466 = 1 ∧ iter 157 28156684193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3128520466 ↔ P 28156684193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3128520466 ≠ iter k 28156684193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2652: u = 1187 + 2652*4096 = 10863779, B = 6257536786, arrivals 120/196. -/
theorem cell11_arrivals :
    iter 120 6257536786 = 1 ∧ iter 196 56317831073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6257536786 ↔ P 56317831073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 195, value 2. -/
theorem cell11_meet : iter 195 6257536786 = iter 195 56317831073 := by
  decide +kernel
/-- Cell 12 at j = 2652: u = 7331 + 2652*8192 = 21732515, B = 12517928722, arrivals 140/216. -/
theorem cell12_arrivals :
    iter 140 12517928722 = 1 ∧ iter 216 112661358497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12517928722 ↔ P 112661358497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 215, value 2. -/
theorem cell12_meet : iter 215 12517928722 = iter 215 112661358497 := by
  decide +kernel
/-- Cell 13 at j = 2652: u = 3235 + 2652*16384 = 43453603, B = 25029275410, arrivals 152/144. -/
theorem cell13_arrivals :
    iter 152 25029275410 = 1 ∧ iter 144 225263478689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25029275410 ↔ P 225263478689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 2. -/
theorem cell13_meet : iter 151 25029275410 = iter 151 225263478689 := by
  decide +kernel
/-- Cell 14 at j = 2652: u = 11427 + 2652*32768 = 86912163, B = 50061405970, arrivals 123/180. -/
theorem cell14_arrivals :
    iter 123 50061405970 = 1 ∧ iter 180 450552653729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50061405970 ↔ P 450552653729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50061405970 ≠ iter k 450552653729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2652: u = 27811 + 2652*131072 = 347630755, B = 200235314962, arrivals 125/147. -/
theorem cell16_arrivals :
    iter 125 200235314962 = 1 ∧ iter 147 1802117834657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200235314962 ↔ P 1802117834657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 146, value 2. -/
theorem cell16_meet : iter 146 200235314962 = iter 146 1802117834657 := by
  decide +kernel
/-- Cell 17 at j = 2652: u = 224419 + 2652*262144 = 695430307, B = 400567856914, arrivals 145/175. -/
theorem cell17_arrivals :
    iter 145 400567856914 = 1 ∧ iter 175 3605110712225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400567856914 ↔ P 3605110712225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 174, value 2. -/
theorem cell17_meet : iter 174 400567856914 = iter 174 3605110712225 := by
  decide +kernel
/-- Cell 18 at j = 2652: u = 93347 + 2652*524288 = 1390505123, B = 800930950930, arrivals 138/287. -/
theorem cell18_arrivals :
    iter 138 800930950930 = 1 ∧ iter 287 7208378558369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800930950930 ↔ P 7208378558369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 800930950930 ≠ iter k 7208378558369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2652: u = 409824419 + 2652*452984832 = 1201725598883, B = 692193944956690, arrivals 151/208. -/
theorem cell28_arrivals :
    iter 151 692193944956690 = 1 ∧ iter 208 6229745504610209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692193944956690 ↔ P 6229745504610209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 692193944956690 ≠ iter k 6229745504610209 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2652: [1, 4, 5, 9, 10, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6110866 ≠ iter k 54997793 ∧
    iter k 48892690 ≠ iter k 440034209 ∧
    iter k 97765138 ≠ iter k 879886241 ∧
    iter k 1564602130 ≠ iter k 14081419169 ∧
    iter k 3128520466 ≠ iter k 28156684193 ∧
    iter k 50061405970 ≠ iter k 450552653729 ∧
    iter k 800930950930 ≠ iter k 7208378558369 ∧
    iter k 692193944956690 ≠ iter k 6229745504610209 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2652

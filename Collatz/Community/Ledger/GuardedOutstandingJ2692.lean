set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2692.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2692, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2692 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2692.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2692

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










/-- Cell 0 at j = 2692: u = 0 + 2692*2 = 5384, B = 3101266, arrivals 71/166. -/
theorem cell0_arrivals :
    iter 71 3101266 = 1 ∧ iter 166 27911393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3101266 ↔ P 27911393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3101266 ≠ iter k 27911393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2692: u = 1 + 2692*4 = 10769, B = 6203026, arrivals 110/75. -/
theorem cell1_arrivals :
    iter 110 6203026 = 1 ∧ iter 75 55827233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6203026 ↔ P 55827233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6203026 ≠ iter k 55827233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2692: u = 7 + 2692*8 = 21543, B = 12408850, arrivals 76/195. -/
theorem cell2_arrivals :
    iter 76 12408850 = 1 ∧ iter 195 111679649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12408850 ↔ P 111679649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12408850 ≠ iter k 111679649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2692: u = 11 + 2692*16 = 43083, B = 24815890, arrivals 215/215. -/
theorem cell3_arrivals :
    iter 215 24815890 = 1 ∧ iter 215 223343009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24815890 ↔ P 223343009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 2552645. -/
theorem cell3_meet : iter 54 24815890 = iter 54 223343009 := by
  decide +kernel
/-- Cell 4 at j = 2692: u = 19 + 2692*32 = 86163, B = 49629970, arrivals 113/113. -/
theorem cell4_arrivals :
    iter 113 49629970 = 1 ∧ iter 113 446669729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49629970 ↔ P 446669729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 3503. -/
theorem cell4_meet : iter 55 49629970 = iter 55 446669729 := by
  decide +kernel
/-- Cell 5 at j = 2692: u = 3 + 2692*64 = 172291, B = 99239698, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 99239698 = 1 ∧ iter 133 893157281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99239698 ↔ P 893157281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 120848699. -/
theorem cell5_meet : iter 33 99239698 = iter 33 893157281 := by
  decide +kernel
/-- Cell 6 at j = 2692: u = 99 + 2692*128 = 344675, B = 198532882, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 198532882 = 1 ∧ iter 115 1786795937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198532882 ↔ P 1786795937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 82, value 4493. -/
theorem cell6_meet : iter 82 198532882 = iter 82 1786795937 := by
  decide +kernel
/-- Cell 7 at j = 2692: u = 35 + 2692*256 = 689187, B = 396971794, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 396971794 = 1 ∧ iter 135 3572746145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396971794 ↔ P 3572746145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39742004. -/
theorem cell7_meet : iter 16 396971794 = iter 16 3572746145 := by
  decide +kernel
/-- Cell 8 at j = 2692: u = 419 + 2692*512 = 1378723, B = 794144530, arrivals 163/82. -/
theorem cell8_arrivals :
    iter 163 794144530 = 1 ∧ iter 82 7147300769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794144530 ↔ P 7147300769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 794144530 ≠ iter k 7147300769 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2692: u = 675 + 2692*1024 = 2757283, B = 1588195090, arrivals 145/324. -/
theorem cell9_arrivals :
    iter 145 1588195090 = 1 ∧ iter 324 14293755809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1588195090 ↔ P 14293755809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1588195090 ≠ iter k 14293755809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2692: u = 163 + 2692*2048 = 5513379, B = 3175706386, arrivals 176/222. -/
theorem cell10_arrivals :
    iter 176 3175706386 = 1 ∧ iter 222 28581357473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3175706386 ↔ P 28581357473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 3175706386 = iter 221 28581357473 := by
  decide +kernel
/-- Cell 11 at j = 2692: u = 1187 + 2692*4096 = 11027619, B = 6351908626, arrivals 204/204. -/
theorem cell11_arrivals :
    iter 204 6351908626 = 1 ∧ iter 204 57167177633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6351908626 ↔ P 57167177633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 763951358. -/
theorem cell11_meet : iter 30 6351908626 = iter 30 57167177633 := by
  decide +kernel
/-- Cell 12 at j = 2692: u = 7331 + 2692*8192 = 22060195, B = 12706672402, arrivals 148/167. -/
theorem cell12_arrivals :
    iter 148 12706672402 = 1 ∧ iter 167 114360051617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12706672402 ↔ P 114360051617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12706672402 ≠ iter k 114360051617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2692: u = 3235 + 2692*16384 = 44108963, B = 25406762770, arrivals 206/179. -/
theorem cell13_arrivals :
    iter 206 25406762770 = 1 ∧ iter 179 228660864929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25406762770 ↔ P 228660864929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25406762770 ≠ iter k 228660864929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2692: u = 11427 + 2692*32768 = 88222883, B = 50816380690, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 50816380690 = 1 ∧ iter 188 457347426209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50816380690 ↔ P 457347426209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 92, value 7367276. -/
theorem cell14_meet : iter 92 50816380690 = iter 92 457347426209 := by
  decide +kernel
/-- Cell 16 at j = 2692: u = 27811 + 2692*131072 = 352873635, B = 203255213842, arrivals 209/209. -/
theorem cell16_arrivals :
    iter 209 203255213842 = 1 ∧ iter 209 1829296924577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203255213842 ↔ P 1829296924577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 33990752. -/
theorem cell16_meet : iter 49 203255213842 = iter 49 1829296924577 := by
  decide +kernel
/-- Cell 17 at j = 2692: u = 224419 + 2692*262144 = 705916067, B = 406607654674, arrivals 153/153. -/
theorem cell17_arrivals :
    iter 153 406607654674 = 1 ∧ iter 153 3659468892065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406607654674 ↔ P 3659468892065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 72, value 38770589. -/
theorem cell17_meet : iter 72 406607654674 = iter 72 3659468892065 := by
  decide +kernel
/-- Cell 18 at j = 2692: u = 93347 + 2692*524288 = 1411476643, B = 813010546450, arrivals 184/184. -/
theorem cell18_arrivals :
    iter 184 813010546450 = 1 ∧ iter 184 7317094918049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813010546450 ↔ P 7317094918049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 10208612. -/
theorem cell18_meet : iter 67 813010546450 = iter 67 7317094918049 := by
  decide +kernel
/-- Cell 28 at j = 2692: u = 409824419 + 2692*452984832 = 1219844992163, B = 702630715485970, arrivals 295/227. -/
theorem cell28_arrivals :
    iter 295 702630715485970 = 1 ∧ iter 227 6323676439373729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702630715485970 ↔ P 6323676439373729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 294, value 2. -/
theorem cell28_meet : iter 294 702630715485970 = iter 294 6323676439373729 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2692: [0, 1, 2, 8, 9, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3101266 ≠ iter k 27911393 ∧
    iter k 6203026 ≠ iter k 55827233 ∧
    iter k 12408850 ≠ iter k 111679649 ∧
    iter k 794144530 ≠ iter k 7147300769 ∧
    iter k 1588195090 ≠ iter k 14293755809 ∧
    iter k 12706672402 ≠ iter k 114360051617 ∧
    iter k 25406762770 ≠ iter k 228660864929 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2692

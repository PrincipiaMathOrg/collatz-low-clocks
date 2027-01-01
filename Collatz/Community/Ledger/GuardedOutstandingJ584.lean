set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 584.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 584, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 584 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 584.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ584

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










/-- Cell 0 at j = 584: u = 0 + 584*2 = 1168, B = 672850, arrivals 83/94. -/
theorem cell0_arrivals :
    iter 83 672850 = 1 ∧ iter 94 6055649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672850 ↔ P 6055649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 672850 ≠ iter k 6055649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 584: u = 1 + 584*4 = 2337, B = 1346194, arrivals 65/92. -/
theorem cell1_arrivals :
    iter 65 1346194 = 1 ∧ iter 92 12115745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1346194 ↔ P 12115745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1346194 ≠ iter k 12115745 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 584: u = 7 + 584*8 = 4679, B = 2695186, arrivals 77/123. -/
theorem cell2_arrivals :
    iter 77 2695186 = 1 ∧ iter 123 24256673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2695186 ↔ P 24256673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 122, value 2. -/
theorem cell2_meet : iter 122 2695186 = iter 122 24256673 := by
  decide +kernel
/-- Cell 3 at j = 584: u = 11 + 584*16 = 9355, B = 5388562, arrivals 124/124. -/
theorem cell3_arrivals :
    iter 124 5388562 = 1 ∧ iter 124 48497057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5388562 ↔ P 48497057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 12818. -/
theorem cell3_meet : iter 42 5388562 = iter 42 48497057 := by
  decide +kernel
/-- Cell 4 at j = 584: u = 19 + 584*32 = 18707, B = 10775314, arrivals 95/152. -/
theorem cell4_arrivals :
    iter 95 10775314 = 1 ∧ iter 152 96977825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10775314 ↔ P 96977825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10775314 ≠ iter k 96977825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 584: u = 3 + 584*64 = 37379, B = 21530386, arrivals 126/172. -/
theorem cell5_arrivals :
    iter 126 21530386 = 1 ∧ iter 172 193773473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21530386 ↔ P 193773473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 171, value 2. -/
theorem cell5_meet : iter 171 21530386 = iter 171 193773473 := by
  decide +kernel
/-- Cell 6 at j = 584: u = 99 + 584*128 = 74851, B = 43114258, arrivals 70/70. -/
theorem cell6_arrivals :
    iter 70 43114258 = 1 ∧ iter 70 388028321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43114258 ↔ P 388028321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 72020. -/
theorem cell6_meet : iter 33 43114258 = iter 33 388028321 := by
  decide +kernel
/-- Cell 7 at j = 584: u = 35 + 584*256 = 149539, B = 86134546, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 86134546 = 1 ∧ iter 90 775210913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86134546 ↔ P 775210913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8623181. -/
theorem cell7_meet : iter 16 86134546 = iter 16 775210913 := by
  decide +kernel
/-- Cell 8 at j = 584: u = 419 + 584*512 = 299427, B = 172470034, arrivals 91/91. -/
theorem cell8_arrivals :
    iter 91 172470034 = 1 ∧ iter 91 1552230305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172470034 ↔ P 1552230305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 12949859. -/
theorem cell8_meet : iter 18 172470034 = iter 18 1552230305 := by
  decide +kernel
/-- Cell 9 at j = 584: u = 675 + 584*1024 = 598691, B = 344846098, arrivals 195/176. -/
theorem cell9_arrivals :
    iter 195 344846098 = 1 ∧ iter 176 3103614881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344846098 ↔ P 3103614881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 344846098 ≠ iter k 3103614881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 584: u = 163 + 584*2048 = 1196195, B = 689008402, arrivals 101/177. -/
theorem cell10_arrivals :
    iter 101 689008402 = 1 ∧ iter 177 6201075617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689008402 ↔ P 6201075617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 689008402 = iter 176 6201075617 := by
  decide +kernel
/-- Cell 11 at j = 584: u = 1187 + 584*4096 = 2393251, B = 1378512658, arrivals 105/102. -/
theorem cell11_arrivals :
    iter 105 1378512658 = 1 ∧ iter 102 12406613921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1378512658 ↔ P 12406613921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1378512658 ≠ iter k 12406613921 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 584: u = 7331 + 584*8192 = 4791459, B = 2759880466, arrivals 155/155. -/
theorem cell12_arrivals :
    iter 155 2759880466 = 1 ∧ iter 155 24838924193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2759880466 ↔ P 24838924193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 5348. -/
theorem cell12_meet : iter 122 2759880466 = iter 122 24838924193 := by
  decide +kernel
/-- Cell 13 at j = 584: u = 3235 + 584*16384 = 9571491, B = 5513178898, arrivals 161/226. -/
theorem cell13_arrivals :
    iter 161 5513178898 = 1 ∧ iter 226 49618610081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5513178898 ↔ P 49618610081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5513178898 ≠ iter k 49618610081 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 584: u = 11427 + 584*32768 = 19147939, B = 11029212946, arrivals 108/108. -/
theorem cell14_arrivals :
    iter 108 11029212946 = 1 ∧ iter 108 99262916513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11029212946 ↔ P 99262916513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 32752991. -/
theorem cell14_meet : iter 29 11029212946 = iter 29 99262916513 := by
  decide +kernel
/-- Cell 16 at j = 584: u = 27811 + 584*131072 = 76573859, B = 44106542866, arrivals 110/110. -/
theorem cell16_arrivals :
    iter 110 44106542866 = 1 ∧ iter 110 396958885793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44106542866 ↔ P 396958885793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 75, value 58412. -/
theorem cell16_meet : iter 75 44106542866 = iter 75 396958885793 := by
  decide +kernel
/-- Cell 17 at j = 584: u = 224419 + 584*262144 = 153316515, B = 88310312722, arrivals 184/165. -/
theorem cell17_arrivals :
    iter 184 88310312722 = 1 ∧ iter 165 794792814497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88310312722 ↔ P 794792814497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 88310312722 ≠ iter k 794792814497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 584: u = 93347 + 584*524288 = 306277539, B = 176415862546, arrivals 82/166. -/
theorem cell18_arrivals :
    iter 82 176415862546 = 1 ∧ iter 166 1587742762913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176415862546 ↔ P 1587742762913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 165, value 2. -/
theorem cell18_meet : iter 165 176415862546 = iter 165 1587742762913 := by
  decide +kernel
/-- Cell 28 at j = 584: u = 409824419 + 584*452984832 = 264952966307, B = 152612908592914, arrivals 209/209. -/
theorem cell28_arrivals :
    iter 209 152612908592914 = 1 ∧ iter 209 1373516177336225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152612908592914 ↔ P 1373516177336225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 47799296570. -/
theorem cell28_meet : iter 37 152612908592914 = iter 37 1373516177336225 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 584: [0, 1, 4, 9, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 672850 ≠ iter k 6055649 ∧
    iter k 1346194 ≠ iter k 12115745 ∧
    iter k 10775314 ≠ iter k 96977825 ∧
    iter k 344846098 ≠ iter k 3103614881 ∧
    iter k 1378512658 ≠ iter k 12406613921 ∧
    iter k 5513178898 ≠ iter k 49618610081 ∧
    iter k 88310312722 ≠ iter k 794792814497 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ584

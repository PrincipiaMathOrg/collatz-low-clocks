set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2757.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2757, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2757 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2757.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2757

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










/-- Cell 0 at j = 2757: u = 0 + 2757*2 = 5514, B = 3176146, arrivals 128/55. -/
theorem cell0_arrivals :
    iter 128 3176146 = 1 ∧ iter 55 28585313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3176146 ↔ P 28585313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3176146 ≠ iter k 28585313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2757: u = 1 + 2757*4 = 11029, B = 6352786, arrivals 56/121. -/
theorem cell1_arrivals :
    iter 56 6352786 = 1 ∧ iter 121 57175073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6352786 ↔ P 57175073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6352786 ≠ iter k 57175073 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2757: u = 7 + 2757*8 = 22063, B = 12708370, arrivals 176/157. -/
theorem cell2_arrivals :
    iter 176 12708370 = 1 ∧ iter 157 114375329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12708370 ↔ P 114375329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12708370 ≠ iter k 114375329 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2757: u = 11 + 2757*16 = 44123, B = 25414930, arrivals 177/104. -/
theorem cell3_arrivals :
    iter 177 25414930 = 1 ∧ iter 104 228734369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25414930 ↔ P 228734369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25414930 ≠ iter k 228734369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2757: u = 19 + 2757*32 = 88243, B = 50828050, arrivals 75/178. -/
theorem cell4_arrivals :
    iter 75 50828050 = 1 ∧ iter 178 457452449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50828050 ↔ P 457452449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50828050 ≠ iter k 457452449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2757: u = 3 + 2757*64 = 176451, B = 101635858, arrivals 114/114. -/
theorem cell5_arrivals :
    iter 114 101635858 = 1 ∧ iter 114 914722721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101635858 ↔ P 914722721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 30941651. -/
theorem cell5_meet : iter 35 101635858 = iter 35 914722721 := by
  decide +kernel
/-- Cell 6 at j = 2757: u = 99 + 2757*128 = 352995, B = 203325202, arrivals 180/180. -/
theorem cell6_arrivals :
    iter 180 203325202 = 1 ∧ iter 180 1829926817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203325202 ↔ P 1829926817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 89, value 78608. -/
theorem cell6_meet : iter 89 203325202 = iter 89 1829926817 := by
  decide +kernel
/-- Cell 7 at j = 2757: u = 35 + 2757*256 = 705827, B = 406556434, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 406556434 = 1 ∧ iter 105 3659007905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406556434 ↔ P 3659007905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 14488004. -/
theorem cell7_meet : iter 27 406556434 = iter 27 3659007905 := by
  decide +kernel
/-- Cell 8 at j = 2757: u = 419 + 2757*512 = 1412003, B = 813313810, arrivals 109/228. -/
theorem cell8_arrivals :
    iter 109 813313810 = 1 ∧ iter 228 7319824289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813313810 ↔ P 7319824289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 813313810 ≠ iter k 7319824289 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2757: u = 675 + 2757*1024 = 2823843, B = 1626533650, arrivals 107/118. -/
theorem cell9_arrivals :
    iter 107 1626533650 = 1 ∧ iter 118 14638802849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1626533650 ↔ P 14638802849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1626533650 ≠ iter k 14638802849 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2757: u = 163 + 2757*2048 = 5646499, B = 3252383506, arrivals 176/176. -/
theorem cell10_arrivals :
    iter 176 3252383506 = 1 ∧ iter 176 29271451553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3252383506 ↔ P 29271451553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 99, value 298388. -/
theorem cell10_meet : iter 99 3252383506 = iter 99 29271451553 := by
  decide +kernel
/-- Cell 11 at j = 2757: u = 1187 + 2757*4096 = 11293859, B = 6505262866, arrivals 128/128. -/
theorem cell11_arrivals :
    iter 128 6505262866 = 1 ∧ iter 128 58547365793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6505262866 ↔ P 58547365793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 33044579. -/
theorem cell11_meet : iter 52 6505262866 = iter 52 58547365793 := by
  decide +kernel
/-- Cell 12 at j = 2757: u = 7331 + 2757*8192 = 22592675, B = 13013380882, arrivals 186/186. -/
theorem cell12_arrivals :
    iter 186 13013380882 = 1 ∧ iter 186 117120427937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13013380882 ↔ P 117120427937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 53, value 11017277. -/
theorem cell12_meet : iter 53 13013380882 = iter 53 117120427937 := by
  decide +kernel
/-- Cell 13 at j = 2757: u = 3235 + 2757*16384 = 45173923, B = 26020179730, arrivals 68/122. -/
theorem cell13_arrivals :
    iter 68 26020179730 = 1 ∧ iter 122 234181617569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26020179730 ↔ P 234181617569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 121, value 2. -/
theorem cell13_meet : iter 121 26020179730 = iter 121 234181617569 := by
  decide +kernel
/-- Cell 14 at j = 2757: u = 11427 + 2757*32768 = 90352803, B = 52043214610, arrivals 253/253. -/
theorem cell14_arrivals :
    iter 253 52043214610 = 1 ∧ iter 253 468388931489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52043214610 ↔ P 468388931489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 33496130. -/
theorem cell14_meet : iter 74 52043214610 = iter 74 468388931489 := by
  decide +kernel
/-- Cell 16 at j = 2757: u = 27811 + 2757*131072 = 361393315, B = 208162549522, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 208162549522 = 1 ∧ iter 133 1873462945697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208162549522 ↔ P 1873462945697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 774461. -/
theorem cell16_meet : iter 64 208162549522 = iter 64 1873462945697 := by
  decide +kernel
/-- Cell 17 at j = 2757: u = 224419 + 2757*262144 = 722955427, B = 416422326034, arrivals 191/172. -/
theorem cell17_arrivals :
    iter 191 416422326034 = 1 ∧ iter 172 3747800934305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416422326034 ↔ P 3747800934305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 416422326034 ≠ iter k 3747800934305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2757: u = 93347 + 2757*524288 = 1445555363, B = 832639889170, arrivals 146/249. -/
theorem cell18_arrivals :
    iter 146 832639889170 = 1 ∧ iter 249 7493759002529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832639889170 ↔ P 7493759002529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 832639889170 ≠ iter k 7493759002529 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2757: u = 409824419 + 2757*452984832 = 1249289006243, B = 719590467596050, arrivals 319/178. -/
theorem cell28_arrivals :
    iter 319 719590467596050 = 1 ∧ iter 178 6476314208364449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719590467596050 ↔ P 6476314208364449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 719590467596050 ≠ iter k 6476314208364449 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2757: [0, 1, 2, 3, 4, 8, 9, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3176146 ≠ iter k 28585313 ∧
    iter k 6352786 ≠ iter k 57175073 ∧
    iter k 12708370 ≠ iter k 114375329 ∧
    iter k 25414930 ≠ iter k 228734369 ∧
    iter k 50828050 ≠ iter k 457452449 ∧
    iter k 813313810 ≠ iter k 7319824289 ∧
    iter k 1626533650 ≠ iter k 14638802849 ∧
    iter k 416422326034 ≠ iter k 3747800934305 ∧
    iter k 832639889170 ≠ iter k 7493759002529 ∧
    iter k 719590467596050 ≠ iter k 6476314208364449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2757

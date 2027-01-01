set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1631.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1631, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1631 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1631.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1631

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










/-- Cell 0 at j = 1631: u = 0 + 1631*2 = 3262, B = 1878994, arrivals 319/105. -/
theorem cell0_arrivals :
    iter 319 1878994 = 1 ∧ iter 105 16910945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1878994 ↔ P 16910945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 318, value 2. -/
theorem cell0_meet : iter 318 1878994 = iter 318 16910945 := by
  decide +kernel
/-- Cell 1 at j = 1631: u = 1 + 1631*4 = 6525, B = 3758482, arrivals 76/103. -/
theorem cell1_arrivals :
    iter 76 3758482 = 1 ∧ iter 103 33826337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3758482 ↔ P 33826337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3758482 ≠ iter k 33826337 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1631: u = 7 + 1631*8 = 13055, B = 7519762, arrivals 142/61. -/
theorem cell2_arrivals :
    iter 142 7519762 = 1 ∧ iter 61 67677857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7519762 ↔ P 67677857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7519762 ≠ iter k 67677857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1631: u = 11 + 1631*16 = 26107, B = 15037714, arrivals 135/173. -/
theorem cell3_arrivals :
    iter 135 15037714 = 1 ∧ iter 173 135339425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15037714 ↔ P 135339425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 172, value 2. -/
theorem cell3_meet : iter 172 15037714 = iter 172 135339425 := by
  decide +kernel
/-- Cell 4 at j = 1631: u = 19 + 1631*32 = 52211, B = 30073618, arrivals 106/174. -/
theorem cell4_arrivals :
    iter 106 30073618 = 1 ∧ iter 174 270662561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30073618 ↔ P 270662561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 173, value 2. -/
theorem cell4_meet : iter 173 30073618 = iter 173 270662561 := by
  decide +kernel
/-- Cell 5 at j = 1631: u = 3 + 1631*64 = 104387, B = 60126994, arrivals 110/164. -/
theorem cell5_arrivals :
    iter 110 60126994 = 1 ∧ iter 164 541142945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60126994 ↔ P 541142945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 60126994 = iter 163 541142945 := by
  decide +kernel
/-- Cell 6 at j = 1631: u = 99 + 1631*128 = 208867, B = 120307474, arrivals 81/108. -/
theorem cell6_arrivals :
    iter 81 120307474 = 1 ∧ iter 108 1082767265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120307474 ↔ P 1082767265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 120307474 ≠ iter k 1082767265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1631: u = 35 + 1631*256 = 417571, B = 240520978, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 240520978 = 1 ∧ iter 96 2164688801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240520978 ↔ P 2164688801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 54178328. -/
theorem cell7_meet : iter 18 240520978 = iter 18 2164688801 := by
  decide +kernel
/-- Cell 8 at j = 1631: u = 419 + 1631*512 = 835491, B = 481242898, arrivals 67/129. -/
theorem cell8_arrivals :
    iter 67 481242898 = 1 ∧ iter 129 4331186081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481242898 ↔ P 4331186081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 128, value 2. -/
theorem cell8_meet : iter 128 481242898 = iter 128 4331186081 := by
  decide +kernel
/-- Cell 9 at j = 1631: u = 675 + 1631*1024 = 1670819, B = 962391826, arrivals 187/187. -/
theorem cell9_arrivals :
    iter 187 962391826 = 1 ∧ iter 187 8661526433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962391826 ↔ P 8661526433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 67, value 326279. -/
theorem cell9_meet : iter 67 962391826 = iter 67 8661526433 := by
  decide +kernel
/-- Cell 10 at j = 1631: u = 163 + 1631*2048 = 3340451, B = 1924099858, arrivals 96/180. -/
theorem cell10_arrivals :
    iter 96 1924099858 = 1 ∧ iter 180 17316898721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1924099858 ↔ P 17316898721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 1924099858 = iter 179 17316898721 := by
  decide +kernel
/-- Cell 11 at j = 1631: u = 1187 + 1631*4096 = 6681763, B = 3848695570, arrivals 113/170. -/
theorem cell11_arrivals :
    iter 113 3848695570 = 1 ∧ iter 170 34638260129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3848695570 ↔ P 34638260129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3848695570 ≠ iter k 34638260129 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1631: u = 7331 + 1631*8192 = 13368483, B = 7700246290, arrivals 190/255. -/
theorem cell12_arrivals :
    iter 190 7700246290 = 1 ∧ iter 255 69302216609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7700246290 ↔ P 69302216609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7700246290 ≠ iter k 69302216609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1631: u = 3235 + 1631*16384 = 26725539, B = 15393910546, arrivals 118/118. -/
theorem cell13_arrivals :
    iter 118 15393910546 = 1 ∧ iter 118 138545194913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15393910546 ↔ P 138545194913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 8136227. -/
theorem cell13_meet : iter 41 15393910546 = iter 41 138545194913 := by
  decide +kernel
/-- Cell 14 at j = 1631: u = 11427 + 1631*32768 = 53456035, B = 30790676242, arrivals 295/173. -/
theorem cell14_arrivals :
    iter 295 30790676242 = 1 ∧ iter 173 277116086177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30790676242 ↔ P 277116086177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 294, value 2. -/
theorem cell14_meet : iter 294 30790676242 = iter 294 277116086177 := by
  decide +kernel
/-- Cell 16 at j = 1631: u = 27811 + 1631*131072 = 213806243, B = 123152396050, arrivals 121/129. -/
theorem cell16_arrivals :
    iter 121 123152396050 = 1 ∧ iter 129 1108371564449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123152396050 ↔ P 1108371564449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 2. -/
theorem cell16_meet : iter 128 123152396050 = iter 128 1108371564449 := by
  decide +kernel
/-- Cell 17 at j = 1631: u = 224419 + 1631*262144 = 427781283, B = 246402019090, arrivals 195/195. -/
theorem cell17_arrivals :
    iter 195 246402019090 = 1 ∧ iter 195 2217618171809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246402019090 ↔ P 2217618171809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 108, value 4907. -/
theorem cell17_meet : iter 108 246402019090 = iter 108 2217618171809 := by
  decide +kernel
/-- Cell 18 at j = 1631: u = 93347 + 1631*524288 = 855207075, B = 492599275282, arrivals 107/177. -/
theorem cell18_arrivals :
    iter 107 492599275282 = 1 ∧ iter 177 4433393477537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492599275282 ↔ P 4433393477537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 176, value 2. -/
theorem cell18_meet : iter 176 492599275282 = iter 176 4433393477537 := by
  decide +kernel
/-- Cell 28 at j = 1631: u = 409824419 + 1631*452984832 = 739228085411, B = 425795377196818, arrivals 201/193. -/
theorem cell28_arrivals :
    iter 201 425795377196818 = 1 ∧ iter 193 3832158394771361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425795377196818 ↔ P 3832158394771361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 200, value 2. -/
theorem cell28_meet : iter 200 425795377196818 = iter 200 3832158394771361 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1631: [1, 2, 6, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3758482 ≠ iter k 33826337 ∧
    iter k 7519762 ≠ iter k 67677857 ∧
    iter k 120307474 ≠ iter k 1082767265 ∧
    iter k 3848695570 ≠ iter k 34638260129 ∧
    iter k 7700246290 ≠ iter k 69302216609 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1631

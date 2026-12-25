set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2737.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2737, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2737 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2737.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2737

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










/-- Cell 0 at j = 2737: u = 0 + 2737*2 = 5474, B = 3153106, arrivals 212/85. -/
theorem cell0_arrivals :
    iter 212 3153106 = 1 ∧ iter 85 28377953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3153106 ↔ P 28377953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3153106 ≠ iter k 28377953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2737: u = 1 + 2737*4 = 10949, B = 6306706, arrivals 86/86. -/
theorem cell1_arrivals :
    iter 86 6306706 = 1 ∧ iter 86 56760353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6306706 ↔ P 56760353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 56954. -/
theorem cell1_meet : iter 48 6306706 = iter 48 56760353 := by
  decide +kernel
/-- Cell 2 at j = 2737: u = 7 + 2737*8 = 21903, B = 12616210, arrivals 130/103. -/
theorem cell2_arrivals :
    iter 130 12616210 = 1 ∧ iter 103 113545889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12616210 ↔ P 113545889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12616210 ≠ iter k 113545889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2737: u = 11 + 2737*16 = 43803, B = 25230610, arrivals 93/150. -/
theorem cell3_arrivals :
    iter 93 25230610 = 1 ∧ iter 150 227075489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25230610 ↔ P 227075489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25230610 ≠ iter k 227075489 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2737: u = 19 + 2737*32 = 87603, B = 50459410, arrivals 132/67. -/
theorem cell4_arrivals :
    iter 132 50459410 = 1 ∧ iter 67 454134689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50459410 ↔ P 454134689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 50459410 ≠ iter k 454134689 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2737: u = 3 + 2737*64 = 175171, B = 100898578, arrivals 263/171. -/
theorem cell5_arrivals :
    iter 263 100898578 = 1 ∧ iter 171 908087201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100898578 ↔ P 908087201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 262, value 2. -/
theorem cell5_meet : iter 262 100898578 = iter 262 908087201 := by
  decide +kernel
/-- Cell 6 at j = 2737: u = 99 + 2737*128 = 350435, B = 201850642, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 201850642 = 1 ∧ iter 134 1816655777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201850642 ↔ P 1816655777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 28772516. -/
theorem cell6_meet : iter 25 201850642 = iter 25 1816655777 := by
  decide +kernel
/-- Cell 7 at j = 2737: u = 35 + 2737*256 = 700707, B = 403607314, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 403607314 = 1 ∧ iter 108 3632465825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403607314 ↔ P 3632465825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 60609458. -/
theorem cell7_meet : iter 17 403607314 = iter 17 3632465825 := by
  decide +kernel
/-- Cell 8 at j = 2737: u = 419 + 2737*512 = 1401763, B = 807415570, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 807415570 = 1 ∧ iter 155 7266740129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807415570 ↔ P 7266740129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 68202614. -/
theorem cell8_meet : iter 21 807415570 = iter 21 7266740129 := by
  decide +kernel
/-- Cell 9 at j = 2737: u = 675 + 2737*1024 = 2803363, B = 1614737170, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 1614737170 = 1 ∧ iter 137 14532634529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1614737170 ↔ P 14532634529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 68198645. -/
theorem cell9_meet : iter 22 1614737170 = iter 22 14532634529 := by
  decide +kernel
/-- Cell 10 at j = 2737: u = 163 + 2737*2048 = 5605539, B = 3228790546, arrivals 176/119. -/
theorem cell10_arrivals :
    iter 176 3228790546 = 1 ∧ iter 119 29059114913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3228790546 ↔ P 29059114913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3228790546 ≠ iter k 29059114913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2737: u = 1187 + 2737*4096 = 11211939, B = 6458076946, arrivals 177/128. -/
theorem cell11_arrivals :
    iter 177 6458076946 = 1 ∧ iter 128 58122692513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6458076946 ↔ P 58122692513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6458076946 ≠ iter k 58122692513 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2737: u = 7331 + 2737*8192 = 22428835, B = 12919009042, arrivals 113/140. -/
theorem cell12_arrivals :
    iter 113 12919009042 = 1 ∧ iter 140 116271081377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12919009042 ↔ P 116271081377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12919009042 ≠ iter k 116271081377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2737: u = 3235 + 2737*16384 = 44846243, B = 25831436050, arrivals 130/114. -/
theorem cell13_arrivals :
    iter 130 25831436050 = 1 ∧ iter 114 232482924449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25831436050 ↔ P 232482924449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 129, value 2. -/
theorem cell13_meet : iter 129 25831436050 = iter 129 232482924449 := by
  decide +kernel
/-- Cell 14 at j = 2737: u = 11427 + 2737*32768 = 89697443, B = 51665727250, arrivals 180/180. -/
theorem cell14_arrivals :
    iter 180 51665727250 = 1 ∧ iter 180 464991545249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51665727250 ↔ P 464991545249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 53, value 43740794. -/
theorem cell14_meet : iter 53 51665727250 = iter 53 464991545249 := by
  decide +kernel
/-- Cell 16 at j = 2737: u = 27811 + 2737*131072 = 358771875, B = 206652600082, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 206652600082 = 1 ∧ iter 133 1859873400737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206652600082 ↔ P 1859873400737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 97, value 3854. -/
theorem cell16_meet : iter 97 206652600082 = iter 97 1859873400737 := by
  decide +kernel
/-- Cell 17 at j = 2737: u = 224419 + 2737*262144 = 717712547, B = 413402427154, arrivals 102/145. -/
theorem cell17_arrivals :
    iter 102 413402427154 = 1 ∧ iter 145 3720621844385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413402427154 ↔ P 3720621844385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 413402427154 ≠ iter k 3720621844385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2737: u = 93347 + 2737*524288 = 1435069603, B = 826600091410, arrivals 276/187. -/
theorem cell18_arrivals :
    iter 276 826600091410 = 1 ∧ iter 187 7439400822689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 826600091410 ↔ P 7439400822689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 826600091410 ≠ iter k 7439400822689 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2737: u = 409824419 + 2737*452984832 = 1240229309603, B = 714372082331410, arrivals 192/192. -/
theorem cell28_arrivals :
    iter 192 714372082331410 = 1 ∧ iter 192 6429348740982689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714372082331410 ↔ P 6429348740982689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 251713919594. -/
theorem cell28_meet : iter 40 714372082331410 = iter 40 6429348740982689 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2737: [0, 2, 3, 4, 10, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3153106 ≠ iter k 28377953 ∧
    iter k 12616210 ≠ iter k 113545889 ∧
    iter k 25230610 ≠ iter k 227075489 ∧
    iter k 50459410 ≠ iter k 454134689 ∧
    iter k 3228790546 ≠ iter k 29059114913 ∧
    iter k 6458076946 ≠ iter k 58122692513 ∧
    iter k 12919009042 ≠ iter k 116271081377 ∧
    iter k 413402427154 ≠ iter k 3720621844385 ∧
    iter k 826600091410 ≠ iter k 7439400822689 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2737

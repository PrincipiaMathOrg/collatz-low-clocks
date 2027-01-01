set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1870.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1870, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1870 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1870.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1870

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










/-- Cell 0 at j = 1870: u = 0 + 1870*2 = 3740, B = 2154322, arrivals 80/110. -/
theorem cell0_arrivals :
    iter 80 2154322 = 1 ∧ iter 110 19388897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2154322 ↔ P 19388897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 2154322 = iter 109 19388897 := by
  decide +kernel
/-- Cell 1 at j = 1870: u = 1 + 1870*4 = 7481, B = 4309138, arrivals 119/81. -/
theorem cell1_arrivals :
    iter 119 4309138 = 1 ∧ iter 81 38782241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4309138 ↔ P 38782241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 4309138 = iter 118 38782241 := by
  decide +kernel
/-- Cell 2 at j = 1870: u = 7 + 1870*8 = 14967, B = 8621074, arrivals 158/158. -/
theorem cell2_arrivals :
    iter 158 8621074 = 1 ∧ iter 158 77589665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8621074 ↔ P 77589665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 587. -/
theorem cell2_meet : iter 82 8621074 = iter 82 77589665 := by
  decide +kernel
/-- Cell 3 at j = 1870: u = 11 + 1870*16 = 29931, B = 17240338, arrivals 140/86. -/
theorem cell3_arrivals :
    iter 140 17240338 = 1 ∧ iter 86 155163041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17240338 ↔ P 155163041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 139, value 2. -/
theorem cell3_meet : iter 139 17240338 = iter 139 155163041 := by
  decide +kernel
/-- Cell 4 at j = 1870: u = 19 + 1870*32 = 59859, B = 34478866, arrivals 122/152. -/
theorem cell4_arrivals :
    iter 122 34478866 = 1 ∧ iter 152 310309793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34478866 ↔ P 310309793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 34478866 = iter 151 310309793 := by
  decide +kernel
/-- Cell 5 at j = 1870: u = 3 + 1870*64 = 119683, B = 68937490, arrivals 77/137. -/
theorem cell5_arrivals :
    iter 77 68937490 = 1 ∧ iter 137 620437409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68937490 ↔ P 620437409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 136, value 2. -/
theorem cell5_meet : iter 136 68937490 = iter 136 620437409 := by
  decide +kernel
/-- Cell 6 at j = 1870: u = 99 + 1870*128 = 239459, B = 137928466, arrivals 86/124. -/
theorem cell6_arrivals :
    iter 86 137928466 = 1 ∧ iter 124 1241356193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137928466 ↔ P 1241356193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2. -/
theorem cell6_meet : iter 123 137928466 = iter 123 1241356193 := by
  decide +kernel
/-- Cell 7 at j = 1870: u = 35 + 1870*256 = 478755, B = 275762962, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 275762962 = 1 ∧ iter 90 2481866657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275762962 ↔ P 2481866657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 3882296. -/
theorem cell7_meet : iter 22 275762962 = iter 22 2481866657 := by
  decide +kernel
/-- Cell 8 at j = 1870: u = 419 + 1870*512 = 957859, B = 551726866, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 551726866 = 1 ∧ iter 118 4965541793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551726866 ↔ P 4965541793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 62139359. -/
theorem cell8_meet : iter 19 551726866 = iter 19 4965541793 := by
  decide +kernel
/-- Cell 9 at j = 1870: u = 675 + 1870*1024 = 1915555, B = 1103359762, arrivals 138/92. -/
theorem cell9_arrivals :
    iter 138 1103359762 = 1 ∧ iter 92 9930237857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103359762 ↔ P 9930237857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 137, value 2. -/
theorem cell9_meet : iter 137 1103359762 = iter 137 9930237857 := by
  decide +kernel
/-- Cell 10 at j = 1870: u = 163 + 1870*2048 = 3829923, B = 2206035730, arrivals 120/120. -/
theorem cell10_arrivals :
    iter 120 2206035730 = 1 ∧ iter 120 19854321569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2206035730 ↔ P 19854321569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 102, value 938. -/
theorem cell10_meet : iter 102 2206035730 = iter 102 19854321569 := by
  decide +kernel
/-- Cell 11 at j = 1870: u = 1187 + 1870*4096 = 7660707, B = 4412567314, arrivals 94/140. -/
theorem cell11_arrivals :
    iter 94 4412567314 = 1 ∧ iter 140 39713105825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4412567314 ↔ P 39713105825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 139, value 2. -/
theorem cell11_meet : iter 139 4412567314 = iter 139 39713105825 := by
  decide +kernel
/-- Cell 12 at j = 1870: u = 7331 + 1870*8192 = 15326371, B = 8827989778, arrivals 168/144. -/
theorem cell12_arrivals :
    iter 168 8827989778 = 1 ∧ iter 144 79451908001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8827989778 ↔ P 79451908001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 8827989778 = iter 167 79451908001 := by
  decide +kernel
/-- Cell 13 at j = 1870: u = 3235 + 1870*16384 = 30641315, B = 17649397522, arrivals 253/215. -/
theorem cell13_arrivals :
    iter 253 17649397522 = 1 ∧ iter 215 158844577697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17649397522 ↔ P 158844577697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 252, value 2. -/
theorem cell13_meet : iter 252 17649397522 = iter 252 158844577697 := by
  decide +kernel
/-- Cell 14 at j = 1870: u = 11427 + 1870*32768 = 61287587, B = 35301650194, arrivals 97/170. -/
theorem cell14_arrivals :
    iter 97 35301650194 = 1 ∧ iter 170 317714851745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35301650194 ↔ P 317714851745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35301650194 ≠ iter k 317714851745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1870: u = 27811 + 1870*131072 = 245132451, B = 141196291858, arrivals 164/145. -/
theorem cell16_arrivals :
    iter 164 141196291858 = 1 ∧ iter 145 1270766626721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141196291858 ↔ P 1270766626721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 141196291858 ≠ iter k 1270766626721 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1870: u = 224419 + 1870*262144 = 490433699, B = 282489810706, arrivals 173/230. -/
theorem cell17_arrivals :
    iter 173 282489810706 = 1 ∧ iter 230 2542408296353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282489810706 ↔ P 2542408296353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 282489810706 ≠ iter k 2542408296353 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1870: u = 93347 + 1870*524288 = 980511907, B = 564774858514, arrivals 117/128. -/
theorem cell18_arrivals :
    iter 117 564774858514 = 1 ∧ iter 128 5082973726625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564774858514 ↔ P 5082973726625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 564774858514 ≠ iter k 5082973726625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1870: u = 409824419 + 1870*452984832 = 847491460259, B = 488155081109266, arrivals 236/236. -/
theorem cell28_arrivals :
    iter 236 488155081109266 = 1 ∧ iter 236 4393395729983393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488155081109266 ↔ P 4393395729983393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 12914926625. -/
theorem cell28_meet : iter 58 488155081109266 = iter 58 4393395729983393 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1870: [14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 35301650194 ≠ iter k 317714851745 ∧
    iter k 141196291858 ≠ iter k 1270766626721 ∧
    iter k 282489810706 ≠ iter k 2542408296353 ∧
    iter k 564774858514 ≠ iter k 5082973726625 :=
  ⟨cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1870

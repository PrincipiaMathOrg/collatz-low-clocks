set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3317.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3317, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3317 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3317.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3317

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










/-- Cell 0 at j = 3317: u = 0 + 3317*2 = 6634, B = 3821266, arrivals 57/168. -/
theorem cell0_arrivals :
    iter 57 3821266 = 1 ∧ iter 168 34391393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3821266 ↔ P 34391393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3821266 ≠ iter k 34391393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3317: u = 1 + 3317*4 = 13269, B = 7643026, arrivals 134/199. -/
theorem cell1_arrivals :
    iter 134 7643026 = 1 ∧ iter 199 68787233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7643026 ↔ P 68787233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7643026 ≠ iter k 68787233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3317: u = 7 + 3317*8 = 26543, B = 15288850, arrivals 135/170. -/
theorem cell2_arrivals :
    iter 135 15288850 = 1 ∧ iter 170 137599649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15288850 ↔ P 137599649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15288850 ≠ iter k 137599649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3317: u = 11 + 3317*16 = 53083, B = 30575890, arrivals 182/136. -/
theorem cell3_arrivals :
    iter 182 30575890 = 1 ∧ iter 136 275183009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30575890 ↔ P 275183009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 181, value 2. -/
theorem cell3_meet : iter 181 30575890 = iter 181 275183009 := by
  decide +kernel
/-- Cell 4 at j = 3317: u = 19 + 3317*32 = 106163, B = 61149970, arrivals 172/137. -/
theorem cell4_arrivals :
    iter 172 61149970 = 1 ∧ iter 137 550349729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61149970 ↔ P 550349729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61149970 ≠ iter k 550349729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3317: u = 3 + 3317*64 = 212291, B = 122279698, arrivals 146/111. -/
theorem cell5_arrivals :
    iter 146 122279698 = 1 ∧ iter 111 1100517281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122279698 ↔ P 1100517281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122279698 ≠ iter k 1100517281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3317: u = 99 + 3317*128 = 424675, B = 244612882, arrivals 185/93. -/
theorem cell6_arrivals :
    iter 185 244612882 = 1 ∧ iter 93 2201515937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244612882 ↔ P 2201515937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 184, value 2. -/
theorem cell6_meet : iter 184 244612882 = iter 184 2201515937 := by
  decide +kernel
/-- Cell 7 at j = 3317: u = 35 + 3317*256 = 849187, B = 489131794, arrivals 102/148. -/
theorem cell7_arrivals :
    iter 102 489131794 = 1 ∧ iter 148 4402186145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489131794 ↔ P 4402186145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 147, value 2. -/
theorem cell7_meet : iter 147 489131794 = iter 147 4402186145 := by
  decide +kernel
/-- Cell 8 at j = 3317: u = 419 + 3317*512 = 1698723, B = 978464530, arrivals 168/168. -/
theorem cell8_arrivals :
    iter 168 978464530 = 1 ∧ iter 168 8806180769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978464530 ↔ P 8806180769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 61988375. -/
theorem cell8_meet : iter 23 978464530 = iter 23 8806180769 := by
  decide +kernel
/-- Cell 9 at j = 3317: u = 675 + 3317*1024 = 3397283, B = 1956835090, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 1956835090 = 1 ∧ iter 142 17611515809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1956835090 ↔ P 17611515809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 19612568. -/
theorem cell9_meet : iter 32 1956835090 = iter 32 17611515809 := by
  decide +kernel
/-- Cell 10 at j = 3317: u = 163 + 3317*2048 = 6793379, B = 3912986386, arrivals 97/178. -/
theorem cell10_arrivals :
    iter 97 3912986386 = 1 ∧ iter 178 35216877473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3912986386 ↔ P 35216877473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3912986386 ≠ iter k 35216877473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3317: u = 1187 + 3317*4096 = 13587619, B = 7826468626, arrivals 320/320. -/
theorem cell11_arrivals :
    iter 320 7826468626 = 1 ∧ iter 320 70438217633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7826468626 ↔ P 70438217633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 167530889. -/
theorem cell11_meet : iter 42 7826468626 = iter 42 70438217633 := by
  decide +kernel
/-- Cell 12 at j = 3317: u = 7331 + 3317*8192 = 27180195, B = 15655792402, arrivals 145/191. -/
theorem cell12_arrivals :
    iter 145 15655792402 = 1 ∧ iter 191 140902131617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15655792402 ↔ P 140902131617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 15655792402 = iter 190 140902131617 := by
  decide +kernel
/-- Cell 13 at j = 3317: u = 3235 + 3317*16384 = 54348963, B = 31305002770, arrivals 100/211. -/
theorem cell13_arrivals :
    iter 100 31305002770 = 1 ∧ iter 211 281745024929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31305002770 ↔ P 281745024929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31305002770 ≠ iter k 281745024929 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3317: u = 11427 + 3317*32768 = 108702883, B = 62612860690, arrivals 212/174. -/
theorem cell14_arrivals :
    iter 212 62612860690 = 1 ∧ iter 174 563515746209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62612860690 ↔ P 563515746209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 62612860690 = iter 211 563515746209 := by
  decide +kernel
/-- Cell 16 at j = 3317: u = 27811 + 3317*131072 = 434793635, B = 250441133842, arrivals 214/203. -/
theorem cell16_arrivals :
    iter 214 250441133842 = 1 ∧ iter 203 2253970204577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250441133842 ↔ P 2253970204577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 250441133842 ≠ iter k 2253970204577 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3317: u = 224419 + 3317*262144 = 869756067, B = 500979494674, arrivals 177/185. -/
theorem cell17_arrivals :
    iter 177 500979494674 = 1 ∧ iter 185 4508815452065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500979494674 ↔ P 4508815452065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 500979494674 = iter 184 4508815452065 := by
  decide +kernel
/-- Cell 18 at j = 3317: u = 93347 + 3317*524288 = 1739156643, B = 1001754226450, arrivals 159/186. -/
theorem cell18_arrivals :
    iter 159 1001754226450 = 1 ∧ iter 186 9015788038049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001754226450 ↔ P 9015788038049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1001754226450 ≠ iter k 9015788038049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3317: u = 409824419 + 3317*452984832 = 1502960512163, B = 865705255005970, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 865705255005970 = 1 ∧ iter 191 7791347295053729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865705255005970 ↔ P 7791347295053729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 82, value 2176509656. -/
theorem cell28_meet : iter 82 865705255005970 = iter 82 7791347295053729 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3317: [0, 1, 2, 4, 5, 10, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3821266 ≠ iter k 34391393 ∧
    iter k 7643026 ≠ iter k 68787233 ∧
    iter k 15288850 ≠ iter k 137599649 ∧
    iter k 61149970 ≠ iter k 550349729 ∧
    iter k 122279698 ≠ iter k 1100517281 ∧
    iter k 3912986386 ≠ iter k 35216877473 ∧
    iter k 31305002770 ≠ iter k 281745024929 ∧
    iter k 250441133842 ≠ iter k 2253970204577 ∧
    iter k 1001754226450 ≠ iter k 9015788038049 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3317

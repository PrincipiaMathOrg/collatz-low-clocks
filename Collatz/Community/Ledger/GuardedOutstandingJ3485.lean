set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3485.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3485, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3485 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3485.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3485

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










/-- Cell 0 at j = 3485: u = 0 + 3485*2 = 6970, B = 4014802, arrivals 111/149. -/
theorem cell0_arrivals :
    iter 111 4014802 = 1 ∧ iter 149 36133217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4014802 ↔ P 36133217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4014802 = iter 148 36133217 := by
  decide +kernel
/-- Cell 1 at j = 3485: u = 1 + 3485*4 = 13941, B = 8030098, arrivals 131/66. -/
theorem cell1_arrivals :
    iter 131 8030098 = 1 ∧ iter 66 72270881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8030098 ↔ P 72270881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8030098 ≠ iter k 72270881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3485: u = 7 + 3485*8 = 27887, B = 16062994, arrivals 67/113. -/
theorem cell2_arrivals :
    iter 67 16062994 = 1 ∧ iter 113 144566945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16062994 ↔ P 144566945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 16062994 = iter 112 144566945 := by
  decide +kernel
/-- Cell 3 at j = 3485: u = 11 + 3485*16 = 55771, B = 32124178, arrivals 190/133. -/
theorem cell3_arrivals :
    iter 190 32124178 = 1 ∧ iter 133 289117601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32124178 ↔ P 289117601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32124178 ≠ iter k 289117601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3485: u = 19 + 3485*32 = 111539, B = 64246546, arrivals 107/180. -/
theorem cell4_arrivals :
    iter 107 64246546 = 1 ∧ iter 180 578218913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64246546 ↔ P 578218913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64246546 ≠ iter k 578218913 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3485: u = 3 + 3485*64 = 223043, B = 128472850, arrivals 238/238. -/
theorem cell5_arrivals :
    iter 238 128472850 = 1 ∧ iter 238 1156255649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128472850 ↔ P 1156255649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 156447227. -/
theorem cell5_meet : iter 33 128472850 = iter 33 1156255649 := by
  decide +kernel
/-- Cell 6 at j = 3485: u = 99 + 3485*128 = 446179, B = 256999186, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 256999186 = 1 ∧ iter 117 2312992673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256999186 ↔ P 2312992673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 93, value 692. -/
theorem cell6_meet : iter 93 256999186 = iter 93 2312992673 := by
  decide +kernel
/-- Cell 7 at j = 3485: u = 35 + 3485*256 = 892195, B = 513904402, arrivals 102/167. -/
theorem cell7_arrivals :
    iter 102 513904402 = 1 ∧ iter 167 4625139617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513904402 ↔ P 4625139617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 513904402 ≠ iter k 4625139617 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3485: u = 419 + 3485*512 = 1784739, B = 1028009746, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1028009746 = 1 ∧ iter 195 9252087713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028009746 ↔ P 9252087713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 52160591. -/
theorem cell8_meet : iter 36 1028009746 = iter 36 9252087713 := by
  decide +kernel
/-- Cell 9 at j = 3485: u = 675 + 3485*1024 = 3569315, B = 2055925522, arrivals 93/120. -/
theorem cell9_arrivals :
    iter 93 2055925522 = 1 ∧ iter 120 18503329697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2055925522 ↔ P 18503329697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2055925522 ≠ iter k 18503329697 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3485: u = 163 + 3485*2048 = 7137443, B = 4111167250, arrivals 75/159. -/
theorem cell10_arrivals :
    iter 75 4111167250 = 1 ∧ iter 159 37000505249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4111167250 ↔ P 37000505249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 4111167250 = iter 158 37000505249 := by
  decide +kernel
/-- Cell 11 at j = 3485: u = 1187 + 3485*4096 = 14275747, B = 8222830354, arrivals 90/209. -/
theorem cell11_arrivals :
    iter 90 8222830354 = 1 ∧ iter 209 74005473185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8222830354 ↔ P 74005473185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8222830354 ≠ iter k 74005473185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3485: u = 7331 + 3485*8192 = 28556451, B = 16448515858, arrivals 142/188. -/
theorem cell12_arrivals :
    iter 142 16448515858 = 1 ∧ iter 188 148036642721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16448515858 ↔ P 148036642721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 16448515858 = iter 187 148036642721 := by
  decide +kernel
/-- Cell 13 at j = 3485: u = 3235 + 3485*16384 = 57101475, B = 32890449682, arrivals 124/211. -/
theorem cell13_arrivals :
    iter 124 32890449682 = 1 ∧ iter 211 296014047137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32890449682 ↔ P 296014047137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32890449682 ≠ iter k 296014047137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3485: u = 11427 + 3485*32768 = 114207907, B = 65783754514, arrivals 212/212. -/
theorem cell14_arrivals :
    iter 212 65783754514 = 1 ∧ iter 212 592053790625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65783754514 ↔ P 592053790625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 138, value 9301616. -/
theorem cell14_meet : iter 138 65783754514 = iter 138 592053790625 := by
  decide +kernel
/-- Cell 16 at j = 3485: u = 27811 + 3485*131072 = 456813731, B = 263124709138, arrivals 184/165. -/
theorem cell16_arrivals :
    iter 184 263124709138 = 1 ∧ iter 165 2368122382241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263124709138 ↔ P 2368122382241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 263124709138 ≠ iter k 2368122382241 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3485: u = 224419 + 3485*262144 = 913796259, B = 526346645266, arrivals 193/204. -/
theorem cell17_arrivals :
    iter 193 526346645266 = 1 ∧ iter 204 4737119807393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526346645266 ↔ P 4737119807393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 526346645266 ≠ iter k 4737119807393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3485: u = 93347 + 3485*524288 = 1827237027, B = 1052488527634, arrivals 167/270. -/
theorem cell18_arrivals :
    iter 167 1052488527634 = 1 ∧ iter 270 9472396748705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052488527634 ↔ P 9472396748705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1052488527634 ≠ iter k 9472396748705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3485: u = 409824419 + 3485*452984832 = 1579061963939, B = 909539691228946, arrivals 202/199. -/
theorem cell28_arrivals :
    iter 202 909539691228946 = 1 ∧ iter 199 8185857221060513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 909539691228946 ↔ P 8185857221060513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 909539691228946 ≠ iter k 8185857221060513 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3485: [1, 3, 4, 7, 9, 11, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8030098 ≠ iter k 72270881 ∧
    iter k 32124178 ≠ iter k 289117601 ∧
    iter k 64246546 ≠ iter k 578218913 ∧
    iter k 513904402 ≠ iter k 4625139617 ∧
    iter k 2055925522 ≠ iter k 18503329697 ∧
    iter k 8222830354 ≠ iter k 74005473185 ∧
    iter k 32890449682 ≠ iter k 296014047137 ∧
    iter k 263124709138 ≠ iter k 2368122382241 ∧
    iter k 526346645266 ≠ iter k 4737119807393 ∧
    iter k 1052488527634 ≠ iter k 9472396748705 ∧
    iter k 909539691228946 ≠ iter k 8185857221060513 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3485

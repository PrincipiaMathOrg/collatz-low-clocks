set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2862.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2862, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2862 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2862.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2862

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










/-- Cell 0 at j = 2862: u = 0 + 2862*2 = 5724, B = 3297106, arrivals 182/79. -/
theorem cell0_arrivals :
    iter 182 3297106 = 1 ∧ iter 79 29673953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3297106 ↔ P 29673953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3297106 ≠ iter k 29673953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2862: u = 1 + 2862*4 = 11449, B = 6594706, arrivals 80/118. -/
theorem cell1_arrivals :
    iter 80 6594706 = 1 ∧ iter 118 59352353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6594706 ↔ P 59352353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6594706 = iter 117 59352353 := by
  decide +kernel
/-- Cell 2 at j = 2862: u = 7 + 2862*8 = 22903, B = 13192210, arrivals 138/146. -/
theorem cell2_arrivals :
    iter 138 13192210 = 1 ∧ iter 146 118729889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13192210 ↔ P 118729889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13192210 = iter 145 118729889 := by
  decide +kernel
/-- Cell 3 at j = 2862: u = 11 + 2862*16 = 45803, B = 26382610, arrivals 139/147. -/
theorem cell3_arrivals :
    iter 139 26382610 = 1 ∧ iter 147 237443489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26382610 ↔ P 237443489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 26382610 = iter 146 237443489 := by
  decide +kernel
/-- Cell 4 at j = 2862: u = 19 + 2862*32 = 91603, B = 52763410, arrivals 140/102. -/
theorem cell4_arrivals :
    iter 140 52763410 = 1 ∧ iter 102 474870689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52763410 ↔ P 474870689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 52763410 = iter 139 474870689 := by
  decide +kernel
/-- Cell 5 at j = 2862: u = 3 + 2862*64 = 183171, B = 105506578, arrivals 84/168. -/
theorem cell5_arrivals :
    iter 84 105506578 = 1 ∧ iter 168 949559201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105506578 ↔ P 949559201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 105506578 = iter 167 949559201 := by
  decide +kernel
/-- Cell 6 at j = 2862: u = 99 + 2862*128 = 366435, B = 211066642, arrivals 142/142. -/
theorem cell6_arrivals :
    iter 142 211066642 = 1 ∧ iter 142 1899599777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211066642 ↔ P 1899599777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 9519464. -/
theorem cell6_meet : iter 33 211066642 = iter 33 1899599777 := by
  decide +kernel
/-- Cell 7 at j = 2862: u = 35 + 2862*256 = 732707, B = 422039314, arrivals 124/170. -/
theorem cell7_arrivals :
    iter 124 422039314 = 1 ∧ iter 170 3798353825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422039314 ↔ P 3798353825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 422039314 = iter 169 3798353825 := by
  decide +kernel
/-- Cell 8 at j = 2862: u = 419 + 2862*512 = 1465763, B = 844279570, arrivals 228/228. -/
theorem cell8_arrivals :
    iter 228 844279570 = 1 ∧ iter 228 7598516129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844279570 ↔ P 7598516129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 95088701. -/
theorem cell8_meet : iter 19 844279570 = iter 19 7598516129 := by
  decide +kernel
/-- Cell 9 at j = 2862: u = 675 + 2862*1024 = 2931363, B = 1688465170, arrivals 107/153. -/
theorem cell9_arrivals :
    iter 107 1688465170 = 1 ∧ iter 153 15196186529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1688465170 ↔ P 15196186529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 1688465170 = iter 152 15196186529 := by
  decide +kernel
/-- Cell 10 at j = 2862: u = 163 + 2862*2048 = 5861539, B = 3376246546, arrivals 92/173. -/
theorem cell10_arrivals :
    iter 92 3376246546 = 1 ∧ iter 173 30386218913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3376246546 ↔ P 30386218913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3376246546 ≠ iter k 30386218913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2862: u = 1187 + 2862*4096 = 11723939, B = 6752988946, arrivals 90/212. -/
theorem cell11_arrivals :
    iter 90 6752988946 = 1 ∧ iter 212 60776900513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6752988946 ↔ P 60776900513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 6752988946 = iter 211 60776900513 := by
  decide +kernel
/-- Cell 12 at j = 2862: u = 7331 + 2862*8192 = 23452835, B = 13508833042, arrivals 156/156. -/
theorem cell12_arrivals :
    iter 156 13508833042 = 1 ∧ iter 156 121579497377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13508833042 ↔ P 121579497377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 57, value 6433163. -/
theorem cell12_meet : iter 57 13508833042 = iter 57 121579497377 := by
  decide +kernel
/-- Cell 13 at j = 2862: u = 3235 + 2862*16384 = 46894243, B = 27011084050, arrivals 130/130. -/
theorem cell13_arrivals :
    iter 130 27011084050 = 1 ∧ iter 130 243099756449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27011084050 ↔ P 243099756449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 114210497. -/
theorem cell13_meet : iter 38 27011084050 = iter 38 243099756449 := by
  decide +kernel
/-- Cell 14 at j = 2862: u = 11427 + 2862*32768 = 93793443, B = 54025023250, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 54025023250 = 1 ∧ iter 177 486225209249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54025023250 ↔ P 486225209249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 112, value 5447. -/
theorem cell14_meet : iter 112 54025023250 = iter 112 486225209249 := by
  decide +kernel
/-- Cell 16 at j = 2862: u = 27811 + 2862*131072 = 375155875, B = 216089784082, arrivals 114/133. -/
theorem cell16_arrivals :
    iter 114 216089784082 = 1 ∧ iter 133 1944808056737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216089784082 ↔ P 1944808056737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 216089784082 ≠ iter k 1944808056737 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2862: u = 224419 + 2862*262144 = 750480547, B = 432276795154, arrivals 115/161. -/
theorem cell17_arrivals :
    iter 115 432276795154 = 1 ∧ iter 161 3890491156385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432276795154 ↔ P 3890491156385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 160, value 2. -/
theorem cell17_meet : iter 160 432276795154 = iter 160 3890491156385 := by
  decide +kernel
/-- Cell 18 at j = 2862: u = 93347 + 2862*524288 = 1500605603, B = 864348827410, arrivals 219/181. -/
theorem cell18_arrivals :
    iter 219 864348827410 = 1 ∧ iter 181 7779139446689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864348827410 ↔ P 7779139446689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 864348827410 = iter 218 7779139446689 := by
  decide +kernel
/-- Cell 28 at j = 2862: u = 409824419 + 2862*452984832 = 1296852413603, B = 746986990235410, arrivals 308/308. -/
theorem cell28_arrivals :
    iter 308 746986990235410 = 1 ∧ iter 308 6722882912118689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746986990235410 ↔ P 6722882912118689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 5558270753. -/
theorem cell28_meet : iter 63 746986990235410 = iter 63 6722882912118689 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2862: [0, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3297106 ≠ iter k 29673953 ∧
    iter k 3376246546 ≠ iter k 30386218913 ∧
    iter k 216089784082 ≠ iter k 1944808056737 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2862

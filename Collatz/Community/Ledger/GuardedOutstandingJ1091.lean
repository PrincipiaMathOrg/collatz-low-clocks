set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1091.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1091, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1091 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1091.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1091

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










/-- Cell 0 at j = 1091: u = 0 + 1091*2 = 2182, B = 1256914, arrivals 76/133. -/
theorem cell0_arrivals :
    iter 76 1256914 = 1 ∧ iter 133 11312225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1256914 ↔ P 11312225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1256914 ≠ iter k 11312225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1091: u = 1 + 1091*4 = 4365, B = 2514322, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 2514322 = 1 ∧ iter 77 22628897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2514322 ↔ P 22628897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 119468. -/
theorem cell1_meet : iter 25 2514322 = iter 25 22628897 := by
  decide +kernel
/-- Cell 2 at j = 1091: u = 7 + 1091*8 = 8735, B = 5031442, arrivals 135/154. -/
theorem cell2_arrivals :
    iter 135 5031442 = 1 ∧ iter 154 45282977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5031442 ↔ P 45282977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5031442 ≠ iter k 45282977 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1091: u = 11 + 1091*16 = 17467, B = 10061074, arrivals 144/144. -/
theorem cell3_arrivals :
    iter 144 10061074 = 1 ∧ iter 144 90549665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10061074 ↔ P 90549665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 112, value 740. -/
theorem cell3_meet : iter 112 10061074 = iter 112 90549665 := by
  decide +kernel
/-- Cell 4 at j = 1091: u = 19 + 1091*32 = 34931, B = 20120338, arrivals 137/110. -/
theorem cell4_arrivals :
    iter 137 20120338 = 1 ∧ iter 110 181083041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20120338 ↔ P 181083041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20120338 ≠ iter k 181083041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1091: u = 3 + 1091*64 = 69827, B = 40220434, arrivals 184/165. -/
theorem cell5_arrivals :
    iter 184 40220434 = 1 ∧ iter 165 361983905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40220434 ↔ P 361983905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 40220434 ≠ iter k 361983905 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1091: u = 99 + 1091*128 = 139747, B = 80494354, arrivals 120/158. -/
theorem cell6_arrivals :
    iter 120 80494354 = 1 ∧ iter 158 724449185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80494354 ↔ P 724449185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 80494354 = iter 157 724449185 := by
  decide +kernel
/-- Cell 7 at j = 1091: u = 35 + 1091*256 = 279331, B = 160894738, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 160894738 = 1 ∧ iter 97 1448052641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160894738 ↔ P 1448052641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 66, value 327287. -/
theorem cell7_meet : iter 66 160894738 = iter 66 1448052641 := by
  decide +kernel
/-- Cell 8 at j = 1091: u = 419 + 1091*512 = 559011, B = 321990418, arrivals 84/160. -/
theorem cell8_arrivals :
    iter 84 321990418 = 1 ∧ iter 160 2897913761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321990418 ↔ P 2897913761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 321990418 = iter 159 2897913761 := by
  decide +kernel
/-- Cell 9 at j = 1091: u = 675 + 1091*1024 = 1117859, B = 643886866, arrivals 88/234. -/
theorem cell9_arrivals :
    iter 88 643886866 = 1 ∧ iter 234 5794981793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643886866 ↔ P 5794981793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 233, value 2. -/
theorem cell9_meet : iter 233 643886866 = iter 233 5794981793 := by
  decide +kernel
/-- Cell 10 at j = 1091: u = 163 + 1091*2048 = 2234531, B = 1287089938, arrivals 162/189. -/
theorem cell10_arrivals :
    iter 162 1287089938 = 1 ∧ iter 189 11583809441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1287089938 ↔ P 11583809441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1287089938 ≠ iter k 11583809441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1091: u = 1187 + 1091*4096 = 4469923, B = 2574675730, arrivals 87/152. -/
theorem cell11_arrivals :
    iter 87 2574675730 = 1 ∧ iter 152 23172081569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2574675730 ↔ P 23172081569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2574675730 ≠ iter k 23172081569 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1091: u = 7331 + 1091*8192 = 8944803, B = 5152206610, arrivals 191/191. -/
theorem cell12_arrivals :
    iter 191 5152206610 = 1 ∧ iter 191 46369859489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5152206610 ↔ P 46369859489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 69, value 35371424. -/
theorem cell12_meet : iter 69 5152206610 = iter 69 46369859489 := by
  decide +kernel
/-- Cell 13 at j = 1091: u = 3235 + 1091*16384 = 17878179, B = 10297831186, arrivals 276/165. -/
theorem cell13_arrivals :
    iter 276 10297831186 = 1 ∧ iter 165 92680480673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10297831186 ↔ P 92680480673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10297831186 ≠ iter k 92680480673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1091: u = 11427 + 1091*32768 = 35761315, B = 20598517522, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 20598517522 = 1 ∧ iter 155 185386657697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20598517522 ↔ P 185386657697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 93, value 1493174. -/
theorem cell14_meet : iter 93 20598517522 = iter 93 185386657697 := by
  decide +kernel
/-- Cell 16 at j = 1091: u = 27811 + 1091*131072 = 143027363, B = 82383761170, arrivals 130/130. -/
theorem cell16_arrivals :
    iter 130 82383761170 = 1 ∧ iter 130 741453850529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82383761170 ↔ P 741453850529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 109, value 821. -/
theorem cell16_meet : iter 109 82383761170 = iter 109 741453850529 := by
  decide +kernel
/-- Cell 17 at j = 1091: u = 224419 + 1091*262144 = 286223523, B = 164864749330, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 164864749330 = 1 ∧ iter 158 1483782743969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164864749330 ↔ P 1483782743969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 82, value 414497. -/
theorem cell17_meet : iter 82 164864749330 = iter 82 1483782743969 := by
  decide +kernel
/-- Cell 18 at j = 1091: u = 93347 + 1091*524288 = 572091555, B = 329524735762, arrivals 197/257. -/
theorem cell18_arrivals :
    iter 197 329524735762 = 1 ∧ iter 257 2965722621857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329524735762 ↔ P 2965722621857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 256, value 2. -/
theorem cell18_meet : iter 256 329524735762 = iter 256 2965722621857 := by
  decide +kernel
/-- Cell 28 at j = 1091: u = 409824419 + 1091*452984832 = 494616276131, B = 284898975051538, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 284898975051538 = 1 ∧ iter 183 2564090775463841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284898975051538 ↔ P 2564090775463841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 153, value 5060. -/
theorem cell28_meet : iter 153 284898975051538 = iter 153 2564090775463841 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1091: [0, 2, 4, 5, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1256914 ≠ iter k 11312225 ∧
    iter k 5031442 ≠ iter k 45282977 ∧
    iter k 20120338 ≠ iter k 181083041 ∧
    iter k 40220434 ≠ iter k 361983905 ∧
    iter k 1287089938 ≠ iter k 11583809441 ∧
    iter k 2574675730 ≠ iter k 23172081569 ∧
    iter k 10297831186 ≠ iter k 92680480673 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1091

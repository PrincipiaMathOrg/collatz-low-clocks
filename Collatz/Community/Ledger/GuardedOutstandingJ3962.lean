set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3962.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3962, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3962 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3962.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3962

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










/-- Cell 0 at j = 3962: u = 0 + 3962*2 = 7924, B = 4564306, arrivals 111/111. -/
theorem cell0_arrivals :
    iter 111 4564306 = 1 ∧ iter 111 41078753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4564306 ↔ P 41078753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 390809. -/
theorem cell0_meet : iter 40 4564306 = iter 40 41078753 := by
  decide +kernel
/-- Cell 1 at j = 3962: u = 1 + 3962*4 = 15849, B = 9129106, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 9129106 = 1 ∧ iter 90 82161953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9129106 ↔ P 82161953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 4826. -/
theorem cell1_meet : iter 41 9129106 = iter 41 82161953 := by
  decide +kernel
/-- Cell 2 at j = 3962: u = 7 + 3962*8 = 31703, B = 18261010, arrivals 148/186. -/
theorem cell2_arrivals :
    iter 148 18261010 = 1 ∧ iter 186 164349089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18261010 ↔ P 164349089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 18261010 = iter 185 164349089 := by
  decide +kernel
/-- Cell 3 at j = 3962: u = 11 + 3962*16 = 63403, B = 36520210, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 36520210 = 1 ∧ iter 149 328681889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36520210 ↔ P 328681889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 1098083. -/
theorem cell3_meet : iter 32 36520210 = iter 32 328681889 := by
  decide +kernel
/-- Cell 4 at j = 3962: u = 19 + 3962*32 = 126803, B = 73038610, arrivals 93/169. -/
theorem cell4_arrivals :
    iter 93 73038610 = 1 ∧ iter 169 657347489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73038610 ↔ P 657347489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 73038610 = iter 168 657347489 := by
  decide +kernel
/-- Cell 5 at j = 3962: u = 3 + 3962*64 = 253571, B = 146056978, arrivals 86/170. -/
theorem cell5_arrivals :
    iter 86 146056978 = 1 ∧ iter 170 1314512801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146056978 ↔ P 1314512801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 146056978 = iter 169 1314512801 := by
  decide +kernel
/-- Cell 6 at j = 3962: u = 99 + 3962*128 = 507235, B = 292167442, arrivals 179/179. -/
theorem cell6_arrivals :
    iter 179 292167442 = 1 ∧ iter 179 2629506977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292167442 ↔ P 2629506977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 54, value 1113086. -/
theorem cell6_meet : iter 54 292167442 = iter 54 2629506977 := by
  decide +kernel
/-- Cell 7 at j = 3962: u = 35 + 3962*256 = 1014307, B = 584240914, arrivals 275/275. -/
theorem cell7_arrivals :
    iter 275 584240914 = 1 ∧ iter 275 5258168225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584240914 ↔ P 5258168225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 176, value 254639. -/
theorem cell7_meet : iter 176 584240914 = iter 176 5258168225 := by
  decide +kernel
/-- Cell 8 at j = 3962: u = 419 + 3962*512 = 2028963, B = 1168682770, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1168682770 = 1 ∧ iter 165 10518144929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168682770 ↔ P 10518144929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 444235286. -/
theorem cell8_meet : iter 22 1168682770 = iter 22 10518144929 := by
  decide +kernel
/-- Cell 9 at j = 3962: u = 675 + 3962*1024 = 4057763, B = 2337271570, arrivals 220/182. -/
theorem cell9_arrivals :
    iter 220 2337271570 = 1 ∧ iter 182 21035444129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2337271570 ↔ P 21035444129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 219, value 2. -/
theorem cell9_meet : iter 219 2337271570 = iter 219 21035444129 := by
  decide +kernel
/-- Cell 10 at j = 3962: u = 163 + 3962*2048 = 8114339, B = 4673859346, arrivals 137/137. -/
theorem cell10_arrivals :
    iter 137 4673859346 = 1 ∧ iter 137 42064734113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4673859346 ↔ P 42064734113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 89, value 66926. -/
theorem cell10_meet : iter 89 4673859346 = iter 89 42064734113 := by
  decide +kernel
/-- Cell 11 at j = 3962: u = 1187 + 3962*4096 = 16229539, B = 9348214546, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 9348214546 = 1 ∧ iter 157 84133930913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9348214546 ↔ P 84133930913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 1235216. -/
theorem cell11_meet : iter 43 9348214546 = iter 43 84133930913 := by
  decide +kernel
/-- Cell 12 at j = 3962: u = 7331 + 3962*8192 = 32464035, B = 18699284242, arrivals 185/185. -/
theorem cell12_arrivals :
    iter 185 18699284242 = 1 ∧ iter 185 168293558177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18699284242 ↔ P 168293558177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 130, value 3827. -/
theorem cell12_meet : iter 130 18699284242 = iter 130 168293558177 := by
  decide +kernel
/-- Cell 13 at j = 3962: u = 3235 + 3962*16384 = 64916643, B = 37391986450, arrivals 159/154. -/
theorem cell13_arrivals :
    iter 159 37391986450 = 1 ∧ iter 154 336527878049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37391986450 ↔ P 336527878049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37391986450 ≠ iter k 336527878049 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3962: u = 11427 + 3962*32768 = 129838243, B = 74786828050, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 74786828050 = 1 ∧ iter 160 673081452449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74786828050 ↔ P 673081452449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 88936832. -/
theorem cell14_meet : iter 43 74786828050 = iter 43 673081452449 := by
  decide +kernel
/-- Cell 16 at j = 3962: u = 27811 + 3962*131072 = 519335075, B = 299137003282, arrivals 127/227. -/
theorem cell16_arrivals :
    iter 127 299137003282 = 1 ∧ iter 227 2692233029537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299137003282 ↔ P 2692233029537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 299137003282 = iter 226 2692233029537 := by
  decide +kernel
/-- Cell 17 at j = 3962: u = 224419 + 3962*262144 = 1038838947, B = 598371233554, arrivals 128/247. -/
theorem cell17_arrivals :
    iter 128 598371233554 = 1 ∧ iter 247 5385341101985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598371233554 ↔ P 5385341101985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 598371233554 ≠ iter k 5385341101985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3962: u = 93347 + 3962*524288 = 2077322403, B = 1196537704210, arrivals 110/129. -/
theorem cell18_arrivals :
    iter 110 1196537704210 = 1 ∧ iter 129 10768839337889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1196537704210 ↔ P 10768839337889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1196537704210 ≠ iter k 10768839337889 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3962: u = 409824419 + 3962*452984832 = 1795135728803, B = 1033998179790610, arrivals 272/264. -/
theorem cell28_arrivals :
    iter 272 1033998179790610 = 1 ∧ iter 264 9305983618115489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033998179790610 ↔ P 9305983618115489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 1033998179790610 = iter 271 9305983618115489 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3962: [13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37391986450 ≠ iter k 336527878049 ∧
    iter k 598371233554 ≠ iter k 5385341101985 ∧
    iter k 1196537704210 ≠ iter k 10768839337889 :=
  ⟨cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3962

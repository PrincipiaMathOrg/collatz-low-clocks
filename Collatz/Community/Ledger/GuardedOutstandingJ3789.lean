set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3789.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3789, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3789 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3789.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3789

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










/-- Cell 0 at j = 3789: u = 0 + 3789*2 = 7578, B = 4365010, arrivals 138/92. -/
theorem cell0_arrivals :
    iter 138 4365010 = 1 ∧ iter 92 39285089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4365010 ↔ P 39285089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4365010 = iter 137 39285089 := by
  decide +kernel
/-- Cell 1 at j = 3789: u = 1 + 3789*4 = 15157, B = 8730514, arrivals 131/177. -/
theorem cell1_arrivals :
    iter 131 8730514 = 1 ∧ iter 177 78574625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8730514 ↔ P 78574625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 8730514 = iter 176 78574625 := by
  decide +kernel
/-- Cell 2 at j = 3789: u = 7 + 3789*8 = 30319, B = 17463826, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 17463826 = 1 ∧ iter 102 157174433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17463826 ↔ P 157174433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 221528. -/
theorem cell2_meet : iter 38 17463826 = iter 38 157174433 := by
  decide +kernel
/-- Cell 3 at j = 3789: u = 11 + 3789*16 = 60635, B = 34925842, arrivals 103/201. -/
theorem cell3_arrivals :
    iter 103 34925842 = 1 ∧ iter 201 314332577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34925842 ↔ P 314332577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 200, value 2. -/
theorem cell3_meet : iter 200 34925842 = iter 200 314332577 := by
  decide +kernel
/-- Cell 4 at j = 3789: u = 19 + 3789*32 = 121267, B = 69849874, arrivals 96/245. -/
theorem cell4_arrivals :
    iter 96 69849874 = 1 ∧ iter 245 628648865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69849874 ↔ P 628648865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69849874 ≠ iter k 628648865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3789: u = 3 + 3789*64 = 242499, B = 139679506, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 139679506 = 1 ∧ iter 135 1257115553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139679506 ↔ P 1257115553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 65, value 568262. -/
theorem cell5_meet : iter 65 139679506 = iter 65 1257115553 := by
  decide +kernel
/-- Cell 6 at j = 3789: u = 99 + 3789*128 = 485091, B = 279412498, arrivals 204/182. -/
theorem cell6_arrivals :
    iter 204 279412498 = 1 ∧ iter 182 2514712481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279412498 ↔ P 2514712481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 279412498 = iter 203 2514712481 := by
  decide +kernel
/-- Cell 7 at j = 3789: u = 35 + 3789*256 = 970019, B = 558731026, arrivals 99/183. -/
theorem cell7_arrivals :
    iter 99 558731026 = 1 ∧ iter 183 5028579233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558731026 ↔ P 5028579233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 182, value 2. -/
theorem cell7_meet : iter 182 558731026 = iter 182 5028579233 := by
  decide +kernel
/-- Cell 8 at j = 3789: u = 419 + 3789*512 = 1940387, B = 1117662994, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 1117662994 = 1 ∧ iter 192 10058966945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1117662994 ↔ P 10058966945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 81, value 1874. -/
theorem cell8_meet : iter 81 1117662994 = iter 81 10058966945 := by
  decide +kernel
/-- Cell 9 at j = 3789: u = 675 + 3789*1024 = 3880611, B = 2235232018, arrivals 101/193. -/
theorem cell9_arrivals :
    iter 101 2235232018 = 1 ∧ iter 193 20117088161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2235232018 ↔ P 20117088161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 2235232018 = iter 192 20117088161 := by
  decide +kernel
/-- Cell 10 at j = 3789: u = 163 + 3789*2048 = 7760035, B = 4469780242, arrivals 186/232. -/
theorem cell10_arrivals :
    iter 186 4469780242 = 1 ∧ iter 232 40228022177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4469780242 ↔ P 40228022177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 231, value 2. -/
theorem cell10_meet : iter 231 4469780242 = iter 231 40228022177 := by
  decide +kernel
/-- Cell 11 at j = 3789: u = 1187 + 3789*4096 = 15520931, B = 8940056338, arrivals 187/157. -/
theorem cell11_arrivals :
    iter 187 8940056338 = 1 ∧ iter 157 80460507041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8940056338 ↔ P 80460507041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8940056338 = iter 186 80460507041 := by
  decide +kernel
/-- Cell 12 at j = 3789: u = 7331 + 3789*8192 = 31046819, B = 17882967826, arrivals 104/150. -/
theorem cell12_arrivals :
    iter 104 17882967826 = 1 ∧ iter 150 160946710433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17882967826 ↔ P 160946710433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 17882967826 = iter 149 160946710433 := by
  decide +kernel
/-- Cell 13 at j = 3789: u = 3235 + 3789*16384 = 62082211, B = 35759353618, arrivals 235/113. -/
theorem cell13_arrivals :
    iter 235 35759353618 = 1 ∧ iter 113 321834182561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35759353618 ↔ P 321834182561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 35759353618 = iter 234 321834182561 := by
  decide +kernel
/-- Cell 14 at j = 3789: u = 11427 + 3789*32768 = 124169379, B = 71521562386, arrivals 236/209. -/
theorem cell14_arrivals :
    iter 236 71521562386 = 1 ∧ iter 209 643694061473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71521562386 ↔ P 643694061473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71521562386 ≠ iter k 643694061473 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3789: u = 27811 + 3789*131072 = 496659619, B = 286075940626, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 286075940626 = 1 ∧ iter 192 2574683465633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286075940626 ↔ P 2574683465633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 63788024. -/
theorem cell16_meet : iter 47 286075940626 = iter 47 2574683465633 := by
  decide +kernel
/-- Cell 17 at j = 3789: u = 224419 + 3789*262144 = 993488035, B = 572249108242, arrivals 201/166. -/
theorem cell17_arrivals :
    iter 201 572249108242 = 1 ∧ iter 166 5150241974177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572249108242 ↔ P 5150241974177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 572249108242 ≠ iter k 5150241974177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3789: u = 93347 + 3789*524288 = 1986620579, B = 1144293453586, arrivals 194/278. -/
theorem cell18_arrivals :
    iter 194 1144293453586 = 1 ∧ iter 278 10298641082273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1144293453586 ↔ P 10298641082273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 277, value 2. -/
theorem cell18_meet : iter 277 1144293453586 = iter 277 10298641082273 := by
  decide +kernel
/-- Cell 28 at j = 3789: u = 409824419 + 3789*452984832 = 1716769352867, B = 988859147251474, arrivals 221/245. -/
theorem cell28_arrivals :
    iter 221 988859147251474 = 1 ∧ iter 245 8899732325263265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988859147251474 ↔ P 8899732325263265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 988859147251474 = iter 244 8899732325263265 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3789: [4, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 69849874 ≠ iter k 628648865 ∧
    iter k 71521562386 ≠ iter k 643694061473 ∧
    iter k 572249108242 ≠ iter k 5150241974177 :=
  ⟨cell4_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3789

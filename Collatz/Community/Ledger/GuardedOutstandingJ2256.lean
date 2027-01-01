set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2256.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2256, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2256 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2256.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2256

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










/-- Cell 0 at j = 2256: u = 0 + 2256*2 = 4512, B = 2598994, arrivals 104/104. -/
theorem cell0_arrivals :
    iter 104 2598994 = 1 ∧ iter 104 23390945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2598994 ↔ P 23390945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 62, value 3134. -/
theorem cell0_meet : iter 62 2598994 = iter 62 23390945 := by
  decide +kernel
/-- Cell 1 at j = 2256: u = 1 + 2256*4 = 9025, B = 5198482, arrivals 51/105. -/
theorem cell1_arrivals :
    iter 51 5198482 = 1 ∧ iter 105 46786337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5198482 ↔ P 46786337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 5198482 = iter 104 46786337 := by
  decide +kernel
/-- Cell 2 at j = 2256: u = 7 + 2256*8 = 18055, B = 10399762, arrivals 136/163. -/
theorem cell2_arrivals :
    iter 136 10399762 = 1 ∧ iter 163 93597857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10399762 ↔ P 93597857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10399762 ≠ iter k 93597857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2256: u = 11 + 2256*16 = 36107, B = 20797714, arrivals 145/145. -/
theorem cell3_arrivals :
    iter 145 20797714 = 1 ∧ iter 145 187179425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20797714 ↔ P 187179425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 62606. -/
theorem cell3_meet : iter 48 20797714 = iter 48 187179425 := by
  decide +kernel
/-- Cell 4 at j = 2256: u = 19 + 2256*32 = 72211, B = 41593618, arrivals 146/146. -/
theorem cell4_arrivals :
    iter 146 41593618 = 1 ∧ iter 146 374342561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41593618 ↔ P 374342561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 833753. -/
theorem cell4_meet : iter 31 41593618 = iter 31 374342561 := by
  decide +kernel
/-- Cell 5 at j = 2256: u = 3 + 2256*64 = 144387, B = 83166994, arrivals 109/212. -/
theorem cell5_arrivals :
    iter 109 83166994 = 1 ∧ iter 212 748502945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83166994 ↔ P 748502945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 83166994 ≠ iter k 748502945 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2256: u = 99 + 2256*128 = 288867, B = 166387474, arrivals 140/305. -/
theorem cell6_arrivals :
    iter 140 166387474 = 1 ∧ iter 305 1497487265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166387474 ↔ P 1497487265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 166387474 ≠ iter k 1497487265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2256: u = 35 + 2256*256 = 577571, B = 332680978, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 332680978 = 1 ∧ iter 157 2994128801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332680978 ↔ P 2994128801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33305663. -/
theorem cell7_meet : iter 16 332680978 = iter 16 2994128801 := by
  decide +kernel
/-- Cell 8 at j = 2256: u = 419 + 2256*512 = 1155491, B = 665562898, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 665562898 = 1 ∧ iter 93 5990066081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665562898 ↔ P 5990066081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 49973582. -/
theorem cell8_meet : iter 18 665562898 = iter 18 5990066081 := by
  decide +kernel
/-- Cell 9 at j = 2256: u = 675 + 2256*1024 = 2310819, B = 1331031826, arrivals 159/151. -/
theorem cell9_arrivals :
    iter 159 1331031826 = 1 ∧ iter 151 11979286433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1331031826 ↔ P 11979286433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 158, value 2. -/
theorem cell9_meet : iter 158 1331031826 = iter 158 11979286433 := by
  decide +kernel
/-- Cell 10 at j = 2256: u = 163 + 2256*2048 = 4620451, B = 2661379858, arrivals 114/128. -/
theorem cell10_arrivals :
    iter 114 2661379858 = 1 ∧ iter 128 23952418721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2661379858 ↔ P 23952418721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 2. -/
theorem cell10_meet : iter 127 2661379858 = iter 127 23952418721 := by
  decide +kernel
/-- Cell 11 at j = 2256: u = 1187 + 2256*4096 = 9241763, B = 5323255570, arrivals 96/218. -/
theorem cell11_arrivals :
    iter 96 5323255570 = 1 ∧ iter 218 47909300129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5323255570 ↔ P 47909300129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 217, value 2. -/
theorem cell11_meet : iter 217 5323255570 = iter 217 47909300129 := by
  decide +kernel
/-- Cell 12 at j = 2256: u = 7331 + 2256*8192 = 18488483, B = 10649366290, arrivals 173/192. -/
theorem cell12_arrivals :
    iter 173 10649366290 = 1 ∧ iter 192 95844296609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10649366290 ↔ P 95844296609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10649366290 ≠ iter k 95844296609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2256: u = 3235 + 2256*16384 = 36965539, B = 21292150546, arrivals 220/163. -/
theorem cell13_arrivals :
    iter 220 21292150546 = 1 ∧ iter 163 191629354913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21292150546 ↔ P 191629354913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21292150546 ≠ iter k 191629354913 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2256: u = 11427 + 2256*32768 = 73936035, B = 42587156242, arrivals 148/221. -/
theorem cell14_arrivals :
    iter 148 42587156242 = 1 ∧ iter 221 383284406177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42587156242 ↔ P 383284406177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42587156242 ≠ iter k 383284406177 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2256: u = 27811 + 2256*131072 = 295726243, B = 170338316050, arrivals 269/185. -/
theorem cell16_arrivals :
    iter 269 170338316050 = 1 ∧ iter 185 1533044844449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170338316050 ↔ P 1533044844449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 268, value 2. -/
theorem cell16_meet : iter 268 170338316050 = iter 268 1533044844449 := by
  decide +kernel
/-- Cell 17 at j = 2256: u = 224419 + 2256*262144 = 591621283, B = 340773859090, arrivals 135/316. -/
theorem cell17_arrivals :
    iter 135 340773859090 = 1 ∧ iter 316 3066964731809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340773859090 ↔ P 3066964731809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 340773859090 ≠ iter k 3066964731809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2256: u = 93347 + 2256*524288 = 1182887075, B = 681342955282, arrivals 168/168. -/
theorem cell18_arrivals :
    iter 168 681342955282 = 1 ∧ iter 168 6132086597537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681342955282 ↔ P 6132086597537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 117, value 19316. -/
theorem cell18_meet : iter 117 681342955282 = iter 117 6132086597537 := by
  decide +kernel
/-- Cell 28 at j = 2256: u = 409824419 + 2256*452984832 = 1022343605411, B = 588869916716818, arrivals 192/192. -/
theorem cell28_arrivals :
    iter 192 588869916716818 = 1 ∧ iter 192 5299829250451361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588869916716818 ↔ P 5299829250451361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 75, value 7018690925. -/
theorem cell28_meet : iter 75 588869916716818 = iter 75 5299829250451361 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2256: [2, 5, 6, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10399762 ≠ iter k 93597857 ∧
    iter k 83166994 ≠ iter k 748502945 ∧
    iter k 166387474 ≠ iter k 1497487265 ∧
    iter k 10649366290 ≠ iter k 95844296609 ∧
    iter k 21292150546 ≠ iter k 191629354913 ∧
    iter k 42587156242 ≠ iter k 383284406177 ∧
    iter k 340773859090 ≠ iter k 3066964731809 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2256

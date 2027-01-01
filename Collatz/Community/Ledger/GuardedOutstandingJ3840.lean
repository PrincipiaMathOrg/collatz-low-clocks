set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3840.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3840, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3840 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3840.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3840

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










/-- Cell 0 at j = 3840: u = 0 + 3840*2 = 7680, B = 4423762, arrivals 157/127. -/
theorem cell0_arrivals :
    iter 157 4423762 = 1 ∧ iter 127 39813857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4423762 ↔ P 39813857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4423762 = iter 156 39813857 := by
  decide +kernel
/-- Cell 1 at j = 3840: u = 1 + 3840*4 = 15361, B = 8848018, arrivals 166/128. -/
theorem cell1_arrivals :
    iter 166 8848018 = 1 ∧ iter 128 79632161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8848018 ↔ P 79632161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 8848018 = iter 165 79632161 := by
  decide +kernel
/-- Cell 2 at j = 3840: u = 7 + 3840*8 = 30727, B = 17698834, arrivals 83/159. -/
theorem cell2_arrivals :
    iter 83 17698834 = 1 ∧ iter 159 159289505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17698834 ↔ P 159289505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 17698834 = iter 158 159289505 := by
  decide +kernel
/-- Cell 3 at j = 3840: u = 11 + 3840*16 = 61451, B = 35395858, arrivals 160/225. -/
theorem cell3_arrivals :
    iter 160 35395858 = 1 ∧ iter 225 318562721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35395858 ↔ P 318562721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35395858 ≠ iter k 318562721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3840: u = 19 + 3840*32 = 122899, B = 70789906, arrivals 161/183. -/
theorem cell4_arrivals :
    iter 161 70789906 = 1 ∧ iter 183 637109153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70789906 ↔ P 637109153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 70789906 = iter 182 637109153 := by
  decide +kernel
/-- Cell 5 at j = 3840: u = 3 + 3840*64 = 245763, B = 141559570, arrivals 227/227. -/
theorem cell5_arrivals :
    iter 227 141559570 = 1 ∧ iter 227 1274036129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141559570 ↔ P 1274036129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 2242046. -/
theorem cell5_meet : iter 25 141559570 = iter 25 1274036129 := by
  decide +kernel
/-- Cell 6 at j = 3840: u = 99 + 3840*128 = 491619, B = 283172626, arrivals 228/209. -/
theorem cell6_arrivals :
    iter 228 283172626 = 1 ∧ iter 209 2548553633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283172626 ↔ P 2548553633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 283172626 ≠ iter k 2548553633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3840: u = 35 + 3840*256 = 983075, B = 566251282, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 566251282 = 1 ∧ iter 88 5096261537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566251282 ↔ P 5096261537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56689067. -/
theorem cell7_meet : iter 16 566251282 = iter 16 5096261537 := by
  decide +kernel
/-- Cell 8 at j = 3840: u = 419 + 3840*512 = 1966499, B = 1132703506, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1132703506 = 1 ∧ iter 165 10194331553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1132703506 ↔ P 10194331553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 85048688. -/
theorem cell8_meet : iter 18 1132703506 = iter 18 10194331553 := by
  decide +kernel
/-- Cell 9 at j = 3840: u = 675 + 3840*1024 = 3932835, B = 2265313042, arrivals 166/212. -/
theorem cell9_arrivals :
    iter 166 2265313042 = 1 ∧ iter 212 20387817377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2265313042 ↔ P 20387817377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 2265313042 = iter 211 20387817377 := by
  decide +kernel
/-- Cell 10 at j = 3840: u = 163 + 3840*2048 = 7864483, B = 4529942290, arrivals 167/140. -/
theorem cell10_arrivals :
    iter 167 4529942290 = 1 ∧ iter 140 40769480609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4529942290 ↔ P 40769480609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4529942290 ≠ iter k 40769480609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3840: u = 1187 + 3840*4096 = 15729827, B = 9060380434, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 9060380434 = 1 ∧ iter 168 81543423905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9060380434 ↔ P 81543423905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 69, value 3161. -/
theorem cell11_meet : iter 69 9060380434 = iter 69 81543423905 := by
  decide +kernel
/-- Cell 12 at j = 3840: u = 7331 + 3840*8192 = 31464611, B = 18123616018, arrivals 169/234. -/
theorem cell12_arrivals :
    iter 169 18123616018 = 1 ∧ iter 234 163112544161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18123616018 ↔ P 163112544161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18123616018 ≠ iter k 163112544161 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3840: u = 3235 + 3840*16384 = 62917795, B = 36240650002, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 36240650002 = 1 ∧ iter 197 326165850017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36240650002 ↔ P 326165850017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 63, value 21842768. -/
theorem cell13_meet : iter 63 36240650002 = iter 63 326165850017 := by
  decide +kernel
/-- Cell 14 at j = 3840: u = 11427 + 3840*32768 = 125840547, B = 72484155154, arrivals 225/225. -/
theorem cell14_arrivals :
    iter 225 72484155154 = 1 ∧ iter 225 652357396385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72484155154 ↔ P 652357396385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 981854585. -/
theorem cell14_meet : iter 49 72484155154 = iter 49 652357396385 := by
  decide +kernel
/-- Cell 16 at j = 3840: u = 27811 + 3840*131072 = 503344291, B = 289926311698, arrivals 227/219. -/
theorem cell16_arrivals :
    iter 227 289926311698 = 1 ∧ iter 219 2609336805281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289926311698 ↔ P 2609336805281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 289926311698 = iter 226 2609336805281 := by
  decide +kernel
/-- Cell 17 at j = 3840: u = 224419 + 3840*262144 = 1006857379, B = 579949850386, arrivals 174/239. -/
theorem cell17_arrivals :
    iter 174 579949850386 = 1 ∧ iter 239 5219548653473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579949850386 ↔ P 5219548653473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 579949850386 ≠ iter k 5219548653473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3840: u = 93347 + 3840*524288 = 2013359267, B = 1159694937874, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 1159694937874 = 1 ∧ iter 148 10437254440865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159694937874 ↔ P 10437254440865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 1163627795. -/
theorem cell18_meet : iter 48 1159694937874 = iter 48 10437254440865 := by
  decide +kernel
/-- Cell 28 at j = 3840: u = 409824419 + 3840*452984832 = 1739871579299, B = 1002166029676306, arrivals 291/245. -/
theorem cell28_arrivals :
    iter 291 1002166029676306 = 1 ∧ iter 245 9019494267086753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002166029676306 ↔ P 9019494267086753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 290, value 2. -/
theorem cell28_meet : iter 290 1002166029676306 = iter 290 9019494267086753 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3840: [3, 6, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 35395858 ≠ iter k 318562721 ∧
    iter k 283172626 ≠ iter k 2548553633 ∧
    iter k 4529942290 ≠ iter k 40769480609 ∧
    iter k 18123616018 ≠ iter k 163112544161 ∧
    iter k 579949850386 ≠ iter k 5219548653473 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3840

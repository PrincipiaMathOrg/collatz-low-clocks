set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1349.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1349, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1349 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1349.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1349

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










/-- Cell 0 at j = 1349: u = 0 + 1349*2 = 2698, B = 1554130, arrivals 127/173. -/
theorem cell0_arrivals :
    iter 127 1554130 = 1 ∧ iter 173 13987169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1554130 ↔ P 13987169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 1554130 = iter 172 13987169 := by
  decide +kernel
/-- Cell 1 at j = 1349: u = 1 + 1349*4 = 5397, B = 3108754, arrivals 55/82. -/
theorem cell1_arrivals :
    iter 55 3108754 = 1 ∧ iter 82 27978785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3108754 ↔ P 27978785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3108754 ≠ iter k 27978785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1349: u = 7 + 1349*8 = 10799, B = 6220306, arrivals 110/205. -/
theorem cell2_arrivals :
    iter 110 6220306 = 1 ∧ iter 205 55982753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6220306 ↔ P 55982753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6220306 ≠ iter k 55982753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1349: u = 11 + 1349*16 = 21595, B = 12438802, arrivals 214/103. -/
theorem cell3_arrivals :
    iter 214 12438802 = 1 ∧ iter 103 111949217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12438802 ↔ P 111949217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12438802 ≠ iter k 111949217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1349: u = 19 + 1349*32 = 43187, B = 24875794, arrivals 107/215. -/
theorem cell4_arrivals :
    iter 107 24875794 = 1 ∧ iter 215 223882145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24875794 ↔ P 223882145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 214, value 2. -/
theorem cell4_meet : iter 214 24875794 = iter 214 223882145 := by
  decide +kernel
/-- Cell 5 at j = 1349: u = 3 + 1349*64 = 86339, B = 49731346, arrivals 86/197. -/
theorem cell5_arrivals :
    iter 86 49731346 = 1 ∧ iter 197 447582113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49731346 ↔ P 447582113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 49731346 ≠ iter k 447582113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1349: u = 99 + 1349*128 = 172771, B = 99516178, arrivals 171/87. -/
theorem cell6_arrivals :
    iter 171 99516178 = 1 ∧ iter 87 895645601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99516178 ↔ P 895645601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 99516178 = iter 170 895645601 := by
  decide +kernel
/-- Cell 7 at j = 1349: u = 35 + 1349*256 = 345379, B = 198938386, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 198938386 = 1 ∧ iter 88 1790445473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198938386 ↔ P 1790445473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 373853. -/
theorem cell7_meet : iter 36 198938386 = iter 36 1790445473 := by
  decide +kernel
/-- Cell 8 at j = 1349: u = 419 + 1349*512 = 691107, B = 398077714, arrivals 97/89. -/
theorem cell8_arrivals :
    iter 97 398077714 = 1 ∧ iter 89 3582699425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398077714 ↔ P 3582699425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 96, value 2. -/
theorem cell8_meet : iter 96 398077714 = iter 96 3582699425 := by
  decide +kernel
/-- Cell 9 at j = 1349: u = 675 + 1349*1024 = 1382051, B = 796061458, arrivals 90/98. -/
theorem cell9_arrivals :
    iter 90 796061458 = 1 ∧ iter 98 7164553121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796061458 ↔ P 7164553121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 97, value 2. -/
theorem cell9_meet : iter 97 796061458 = iter 97 7164553121 := by
  decide +kernel
/-- Cell 10 at j = 1349: u = 163 + 1349*2048 = 2762915, B = 1591439122, arrivals 183/221. -/
theorem cell10_arrivals :
    iter 183 1591439122 = 1 ∧ iter 221 14322952097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1591439122 ↔ P 14322952097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 220, value 2. -/
theorem cell10_meet : iter 220 1591439122 = iter 220 14322952097 := by
  decide +kernel
/-- Cell 11 at j = 1349: u = 1187 + 1349*4096 = 5526691, B = 3183374098, arrivals 241/203. -/
theorem cell11_arrivals :
    iter 241 3183374098 = 1 ∧ iter 203 28650366881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3183374098 ↔ P 28650366881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 240, value 2. -/
theorem cell11_meet : iter 240 3183374098 = iter 240 28650366881 := by
  decide +kernel
/-- Cell 12 at j = 1349: u = 7331 + 1349*8192 = 11058339, B = 6369603346, arrivals 120/120. -/
theorem cell12_arrivals :
    iter 120 6369603346 = 1 ∧ iter 120 57326430113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6369603346 ↔ P 57326430113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 80, value 192170. -/
theorem cell12_meet : iter 80 6369603346 = iter 80 57326430113 := by
  decide +kernel
/-- Cell 13 at j = 1349: u = 3235 + 1349*16384 = 22105251, B = 12732624658, arrivals 178/151. -/
theorem cell13_arrivals :
    iter 178 12732624658 = 1 ∧ iter 151 114593621921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12732624658 ↔ P 114593621921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12732624658 ≠ iter k 114593621921 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1349: u = 11427 + 1349*32768 = 44215459, B = 25468104466, arrivals 206/141. -/
theorem cell14_arrivals :
    iter 206 25468104466 = 1 ∧ iter 141 229212940193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25468104466 ↔ P 229212940193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25468104466 ≠ iter k 229212940193 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1349: u = 27811 + 1349*131072 = 176843939, B = 101862108946, arrivals 189/208. -/
theorem cell16_arrivals :
    iter 189 101862108946 = 1 ∧ iter 208 916758980513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101862108946 ↔ P 916758980513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 101862108946 ≠ iter k 916758980513 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1349: u = 224419 + 1349*262144 = 353856675, B = 203821444882, arrivals 136/247. -/
theorem cell17_arrivals :
    iter 136 203821444882 = 1 ∧ iter 247 1834393003937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203821444882 ↔ P 1834393003937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 203821444882 ≠ iter k 1834393003937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1349: u = 93347 + 1349*524288 = 707357859, B = 407438126866, arrivals 191/205. -/
theorem cell18_arrivals :
    iter 191 407438126866 = 1 ∧ iter 205 3666943141793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407438126866 ↔ P 3666943141793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 407438126866 = iter 204 3666943141793 := by
  decide +kernel
/-- Cell 28 at j = 1349: u = 409824419 + 1349*452984832 = 611486362787, B = 352216144965394, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 352216144965394 = 1 ∧ iter 245 3169945304688545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352216144965394 ↔ P 3169945304688545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 8283061118. -/
theorem cell28_meet : iter 55 352216144965394 = iter 55 3169945304688545 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1349: [1, 2, 3, 5, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3108754 ≠ iter k 27978785 ∧
    iter k 6220306 ≠ iter k 55982753 ∧
    iter k 12438802 ≠ iter k 111949217 ∧
    iter k 49731346 ≠ iter k 447582113 ∧
    iter k 12732624658 ≠ iter k 114593621921 ∧
    iter k 25468104466 ≠ iter k 229212940193 ∧
    iter k 101862108946 ≠ iter k 916758980513 ∧
    iter k 203821444882 ≠ iter k 1834393003937 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1349

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2608.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2608, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2608 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2608.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2608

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










/-- Cell 0 at j = 2608: u = 0 + 2608*2 = 5216, B = 3004498, arrivals 128/93. -/
theorem cell0_arrivals :
    iter 128 3004498 = 1 ∧ iter 93 27040481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3004498 ↔ P 27040481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3004498 ≠ iter k 27040481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2608: u = 1 + 2608*4 = 10433, B = 6009490, arrivals 78/94. -/
theorem cell1_arrivals :
    iter 78 6009490 = 1 ∧ iter 94 54085409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6009490 ↔ P 54085409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 2. -/
theorem cell1_meet : iter 93 6009490 = iter 93 54085409 := by
  decide +kernel
/-- Cell 2 at j = 2608: u = 7 + 2608*8 = 20871, B = 12021778, arrivals 103/111. -/
theorem cell2_arrivals :
    iter 103 12021778 = 1 ∧ iter 111 108196001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12021778 ↔ P 108196001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 12021778 = iter 110 108196001 := by
  decide +kernel
/-- Cell 3 at j = 2608: u = 11 + 2608*16 = 41739, B = 24041746, arrivals 112/112. -/
theorem cell3_arrivals :
    iter 112 24041746 = 1 ∧ iter 112 216375713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24041746 ↔ P 216375713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 74, value 1721. -/
theorem cell3_meet : iter 74 24041746 = iter 74 216375713 := by
  decide +kernel
/-- Cell 4 at j = 2608: u = 19 + 2608*32 = 83475, B = 48081682, arrivals 97/151. -/
theorem cell4_arrivals :
    iter 97 48081682 = 1 ∧ iter 151 432735137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48081682 ↔ P 432735137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 48081682 = iter 150 432735137 := by
  decide +kernel
/-- Cell 5 at j = 2608: u = 3 + 2608*64 = 166915, B = 96143122, arrivals 179/68. -/
theorem cell5_arrivals :
    iter 179 96143122 = 1 ∧ iter 68 865288097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96143122 ↔ P 865288097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 96143122 ≠ iter k 865288097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2608: u = 99 + 2608*128 = 333923, B = 192339730, arrivals 191/172. -/
theorem cell6_arrivals :
    iter 191 192339730 = 1 ∧ iter 172 1731057569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192339730 ↔ P 1731057569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 192339730 ≠ iter k 1731057569 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2608: u = 35 + 2608*256 = 667683, B = 384585490, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 384585490 = 1 ∧ iter 173 3461269409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384585490 ↔ P 3461269409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38501975. -/
theorem cell7_meet : iter 16 384585490 = iter 16 3461269409 := by
  decide +kernel
/-- Cell 8 at j = 2608: u = 419 + 2608*512 = 1335715, B = 769371922, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 769371922 = 1 ∧ iter 174 6924347297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769371922 ↔ P 6924347297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 57768050. -/
theorem cell8_meet : iter 18 769371922 = iter 18 6924347297 := by
  decide +kernel
/-- Cell 9 at j = 2608: u = 675 + 2608*1024 = 2671267, B = 1538649874, arrivals 72/156. -/
theorem cell9_arrivals :
    iter 72 1538649874 = 1 ∧ iter 156 13847848865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1538649874 ↔ P 13847848865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 1538649874 = iter 155 13847848865 := by
  decide +kernel
/-- Cell 10 at j = 2608: u = 163 + 2608*2048 = 5341347, B = 3076615954, arrivals 119/222. -/
theorem cell10_arrivals :
    iter 119 3076615954 = 1 ∧ iter 222 27689543585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3076615954 ↔ P 27689543585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3076615954 ≠ iter k 27689543585 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2608: u = 1187 + 2608*4096 = 10683555, B = 6153727762, arrivals 88/177. -/
theorem cell11_arrivals :
    iter 88 6153727762 = 1 ∧ iter 177 55383549857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6153727762 ↔ P 55383549857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6153727762 ≠ iter k 55383549857 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2608: u = 7331 + 2608*8192 = 21372067, B = 12310310674, arrivals 178/197. -/
theorem cell12_arrivals :
    iter 178 12310310674 = 1 ∧ iter 197 110792796065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12310310674 ↔ P 110792796065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12310310674 ≠ iter k 110792796065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2608: u = 3235 + 2608*16384 = 42732707, B = 24614039314, arrivals 217/179. -/
theorem cell13_arrivals :
    iter 217 24614039314 = 1 ∧ iter 179 221526353825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24614039314 ↔ P 221526353825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 24614039314 = iter 216 221526353825 := by
  decide +kernel
/-- Cell 14 at j = 2608: u = 11427 + 2608*32768 = 85470371, B = 49230933778, arrivals 145/142. -/
theorem cell14_arrivals :
    iter 145 49230933778 = 1 ∧ iter 142 443078404001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49230933778 ↔ P 443078404001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49230933778 ≠ iter k 443078404001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2608: u = 27811 + 2608*131072 = 341863587, B = 196913426194, arrivals 125/228. -/
theorem cell16_arrivals :
    iter 125 196913426194 = 1 ∧ iter 228 1772220835745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196913426194 ↔ P 1772220835745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 196913426194 ≠ iter k 1772220835745 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2608: u = 224419 + 2608*262144 = 683895971, B = 393924079378, arrivals 183/183. -/
theorem cell17_arrivals :
    iter 183 393924079378 = 1 ∧ iter 183 3545316714401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393924079378 ↔ P 3545316714401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 57, value 6947930. -/
theorem cell17_meet : iter 57 393924079378 = iter 57 3545316714401 := by
  decide +kernel
/-- Cell 18 at j = 2608: u = 93347 + 2608*524288 = 1367436451, B = 787643395858, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 787643395858 = 1 ∧ iter 192 7088790562721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787643395858 ↔ P 7088790562721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 34691447. -/
theorem cell18_meet : iter 43 787643395858 = iter 43 7088790562721 := by
  decide +kernel
/-- Cell 28 at j = 2608: u = 409824419 + 2608*452984832 = 1181794266275, B = 680713497374482, arrivals 189/216. -/
theorem cell28_arrivals :
    iter 189 680713497374482 = 1 ∧ iter 216 6126421476370337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680713497374482 ↔ P 6126421476370337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 680713497374482 ≠ iter k 6126421476370337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2608: [0, 5, 6, 10, 11, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3004498 ≠ iter k 27040481 ∧
    iter k 96143122 ≠ iter k 865288097 ∧
    iter k 192339730 ≠ iter k 1731057569 ∧
    iter k 3076615954 ≠ iter k 27689543585 ∧
    iter k 6153727762 ≠ iter k 55383549857 ∧
    iter k 12310310674 ≠ iter k 110792796065 ∧
    iter k 49230933778 ≠ iter k 443078404001 ∧
    iter k 196913426194 ≠ iter k 1772220835745 ∧
    iter k 680713497374482 ≠ iter k 6126421476370337 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2608

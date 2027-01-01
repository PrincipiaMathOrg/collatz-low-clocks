set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3288.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3288, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3288 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3288.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3288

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










/-- Cell 0 at j = 3288: u = 0 + 3288*2 = 6576, B = 3787858, arrivals 152/71. -/
theorem cell0_arrivals :
    iter 152 3787858 = 1 ∧ iter 71 34090721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3787858 ↔ P 34090721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3787858 ≠ iter k 34090721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3288: u = 1 + 3288*4 = 13153, B = 7576210, arrivals 153/72. -/
theorem cell1_arrivals :
    iter 153 7576210 = 1 ∧ iter 72 68185889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7576210 ↔ P 68185889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7576210 ≠ iter k 68185889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3288: u = 7 + 3288*8 = 26311, B = 15155218, arrivals 135/73. -/
theorem cell2_arrivals :
    iter 135 15155218 = 1 ∧ iter 73 136396961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15155218 ↔ P 136396961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 15155218 = iter 134 136396961 := by
  decide +kernel
/-- Cell 3 at j = 3288: u = 11 + 3288*16 = 52619, B = 30308626, arrivals 90/74. -/
theorem cell3_arrivals :
    iter 90 30308626 = 1 ∧ iter 74 272777633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30308626 ↔ P 272777633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 89, value 2. -/
theorem cell3_meet : iter 89 30308626 = iter 89 272777633 := by
  decide +kernel
/-- Cell 4 at j = 3288: u = 19 + 3288*32 = 105235, B = 60615442, arrivals 107/107. -/
theorem cell4_arrivals :
    iter 107 60615442 = 1 ∧ iter 107 545538977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60615442 ↔ P 545538977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 768899. -/
theorem cell4_meet : iter 38 60615442 = iter 38 545538977 := by
  decide +kernel
/-- Cell 5 at j = 3288: u = 3 + 3288*64 = 210435, B = 121210642, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 121210642 = 1 ∧ iter 108 1090895777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121210642 ↔ P 1090895777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 21647. -/
theorem cell5_meet : iter 60 121210642 = iter 60 1090895777 := by
  decide +kernel
/-- Cell 6 at j = 3288: u = 99 + 3288*128 = 420963, B = 242474770, arrivals 93/93. -/
theorem cell6_arrivals :
    iter 93 242474770 = 1 ∧ iter 93 2182272929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242474770 ↔ P 2182272929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 17281613. -/
theorem cell6_meet : iter 26 242474770 = iter 26 2182272929 := by
  decide +kernel
/-- Cell 7 at j = 3288: u = 35 + 3288*256 = 841763, B = 484855570, arrivals 232/232. -/
theorem cell7_arrivals :
    iter 232 484855570 = 1 ∧ iter 232 4363700129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484855570 ↔ P 4363700129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48540305. -/
theorem cell7_meet : iter 16 484855570 = iter 16 4363700129 := by
  decide +kernel
/-- Cell 8 at j = 3288: u = 419 + 3288*512 = 1683875, B = 969912082, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 969912082 = 1 ∧ iter 122 8729208737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969912082 ↔ P 8729208737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 72825545. -/
theorem cell8_meet : iter 18 969912082 = iter 18 8729208737 := by
  decide +kernel
/-- Cell 9 at j = 3288: u = 675 + 3288*1024 = 3367587, B = 1939730194, arrivals 123/80. -/
theorem cell9_arrivals :
    iter 123 1939730194 = 1 ∧ iter 80 17457571745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1939730194 ↔ P 17457571745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1939730194 ≠ iter k 17457571745 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3288: u = 163 + 3288*2048 = 6733987, B = 3878776594, arrivals 81/189. -/
theorem cell10_arrivals :
    iter 81 3878776594 = 1 ∧ iter 189 34908989345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3878776594 ↔ P 34908989345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3878776594 = iter 188 34908989345 := by
  decide +kernel
/-- Cell 11 at j = 3288: u = 1187 + 3288*4096 = 13468835, B = 7758049042, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 7758049042 = 1 ∧ iter 163 69822441377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7758049042 ↔ P 69822441377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 7289606. -/
theorem cell11_meet : iter 37 7758049042 = iter 37 69822441377 := by
  decide +kernel
/-- Cell 12 at j = 3288: u = 7331 + 3288*8192 = 26942627, B = 15518953234, arrivals 191/237. -/
theorem cell12_arrivals :
    iter 191 15518953234 = 1 ∧ iter 237 139670579105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15518953234 ↔ P 139670579105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 236, value 2. -/
theorem cell12_meet : iter 236 15518953234 = iter 236 139670579105 := by
  decide +kernel
/-- Cell 13 at j = 3288: u = 3235 + 3288*16384 = 53873827, B = 31031324434, arrivals 165/211. -/
theorem cell13_arrivals :
    iter 165 31031324434 = 1 ∧ iter 211 279281919905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31031324434 ↔ P 279281919905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 31031324434 = iter 210 279281919905 := by
  decide +kernel
/-- Cell 14 at j = 3288: u = 11427 + 3288*32768 = 107752611, B = 62065504018, arrivals 258/117. -/
theorem cell14_arrivals :
    iter 258 62065504018 = 1 ∧ iter 117 558589536161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62065504018 ↔ P 558589536161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62065504018 ≠ iter k 558589536161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3288: u = 27811 + 3288*131072 = 430992547, B = 248251707154, arrivals 195/260. -/
theorem cell16_arrivals :
    iter 195 248251707154 = 1 ∧ iter 260 2234265364385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248251707154 ↔ P 2234265364385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 248251707154 ≠ iter k 2234265364385 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3288: u = 224419 + 3288*262144 = 862153891, B = 496600641298, arrivals 150/261. -/
theorem cell17_arrivals :
    iter 150 496600641298 = 1 ∧ iter 261 4469405771681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496600641298 ↔ P 4469405771681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 496600641298 ≠ iter k 4469405771681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3288: u = 93347 + 3288*524288 = 1723952291, B = 992996519698, arrivals 113/262. -/
theorem cell18_arrivals :
    iter 113 992996519698 = 1 ∧ iter 262 8936968677281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992996519698 ↔ P 8936968677281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 992996519698 ≠ iter k 8936968677281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3288: u = 409824419 + 3288*452984832 = 1489823952035, B = 858138596372242, arrivals 248/178. -/
theorem cell28_arrivals :
    iter 248 858138596372242 = 1 ∧ iter 178 7723247367350177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858138596372242 ↔ P 7723247367350177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 858138596372242 = iter 247 7723247367350177 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3288: [0, 1, 9, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3787858 ≠ iter k 34090721 ∧
    iter k 7576210 ≠ iter k 68185889 ∧
    iter k 1939730194 ≠ iter k 17457571745 ∧
    iter k 62065504018 ≠ iter k 558589536161 ∧
    iter k 248251707154 ≠ iter k 2234265364385 ∧
    iter k 496600641298 ≠ iter k 4469405771681 ∧
    iter k 992996519698 ≠ iter k 8936968677281 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell9_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3288

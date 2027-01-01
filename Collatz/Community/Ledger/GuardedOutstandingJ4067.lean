set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4067.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4067, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4067 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4067.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4067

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










/-- Cell 0 at j = 4067: u = 0 + 4067*2 = 8134, B = 4685266, arrivals 54/89. -/
theorem cell0_arrivals :
    iter 54 4685266 = 1 ∧ iter 89 42167393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4685266 ↔ P 42167393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4685266 ≠ iter k 42167393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4067: u = 1 + 4067*4 = 16269, B = 9371026, arrivals 71/71. -/
theorem cell1_arrivals :
    iter 71 9371026 = 1 ∧ iter 71 84339233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9371026 ↔ P 84339233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 197894. -/
theorem cell1_meet : iter 23 9371026 = iter 23 84339233 := by
  decide +kernel
/-- Cell 2 at j = 4067: u = 7 + 4067*8 = 32543, B = 18744850, arrivals 121/129. -/
theorem cell2_arrivals :
    iter 121 18744850 = 1 ∧ iter 129 168703649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18744850 ↔ P 168703649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 18744850 = iter 128 168703649 := by
  decide +kernel
/-- Cell 3 at j = 4067: u = 11 + 4067*16 = 65083, B = 37487890, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 37487890 = 1 ∧ iter 168 337391009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37487890 ↔ P 337391009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 9173. -/
theorem cell3_meet : iter 96 37487890 = iter 96 337391009 := by
  decide +kernel
/-- Cell 4 at j = 4067: u = 19 + 4067*32 = 130163, B = 74973970, arrivals 107/234. -/
theorem cell4_arrivals :
    iter 107 74973970 = 1 ∧ iter 234 674765729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74973970 ↔ P 674765729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74973970 ≠ iter k 674765729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4067: u = 3 + 4067*64 = 260291, B = 149927698, arrivals 75/140. -/
theorem cell5_arrivals :
    iter 75 149927698 = 1 ∧ iter 140 1349349281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149927698 ↔ P 1349349281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 149927698 ≠ iter k 1349349281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4067: u = 99 + 4067*128 = 520675, B = 299908882, arrivals 171/171. -/
theorem cell6_arrivals :
    iter 171 299908882 = 1 ∧ iter 171 2699179937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299908882 ↔ P 2699179937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 28500059. -/
theorem cell6_meet : iter 24 299908882 = iter 24 2699179937 := by
  decide +kernel
/-- Cell 7 at j = 4067: u = 35 + 4067*256 = 1041187, B = 599723794, arrivals 199/126. -/
theorem cell7_arrivals :
    iter 199 599723794 = 1 ∧ iter 126 5397514145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599723794 ↔ P 5397514145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 599723794 ≠ iter k 5397514145 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4067: u = 419 + 4067*512 = 2082723, B = 1199648530, arrivals 143/116. -/
theorem cell8_arrivals :
    iter 143 1199648530 = 1 ∧ iter 116 10796836769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199648530 ↔ P 10796836769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1199648530 ≠ iter k 10796836769 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4067: u = 675 + 4067*1024 = 4165283, B = 2399203090, arrivals 209/112. -/
theorem cell9_arrivals :
    iter 209 2399203090 = 1 ∧ iter 112 21592827809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2399203090 ↔ P 21592827809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2399203090 ≠ iter k 21592827809 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4067: u = 163 + 4067*2048 = 8329379, B = 4797722386, arrivals 175/129. -/
theorem cell10_arrivals :
    iter 175 4797722386 = 1 ∧ iter 129 43179501473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4797722386 ↔ P 43179501473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4797722386 = iter 174 43179501473 := by
  decide +kernel
/-- Cell 11 at j = 4067: u = 1187 + 4067*4096 = 16659619, B = 9595940626, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 9595940626 = 1 ∧ iter 114 86363465633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9595940626 ↔ P 86363465633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 200594. -/
theorem cell11_meet : iter 52 9595940626 = iter 52 86363465633 := by
  decide +kernel
/-- Cell 12 at j = 4067: u = 7331 + 4067*8192 = 33324195, B = 19194736402, arrivals 147/223. -/
theorem cell12_arrivals :
    iter 147 19194736402 = 1 ∧ iter 223 172752627617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19194736402 ↔ P 172752627617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 19194736402 = iter 222 172752627617 := by
  decide +kernel
/-- Cell 13 at j = 4067: u = 3235 + 4067*16384 = 66636963, B = 38382890770, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 38382890770 = 1 ∧ iter 148 345446016929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38382890770 ↔ P 345446016929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 9628265. -/
theorem cell13_meet : iter 50 38382890770 = iter 50 345446016929 := by
  decide +kernel
/-- Cell 14 at j = 4067: u = 11427 + 4067*32768 = 133278883, B = 76768636690, arrivals 225/309. -/
theorem cell14_arrivals :
    iter 225 76768636690 = 1 ∧ iter 309 690917730209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76768636690 ↔ P 690917730209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 308, value 2. -/
theorem cell14_meet : iter 308 76768636690 = iter 308 690917730209 := by
  decide +kernel
/-- Cell 16 at j = 4067: u = 27811 + 4067*131072 = 533097635, B = 307064237842, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 307064237842 = 1 ∧ iter 162 2763578140577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307064237842 ↔ P 2763578140577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 911875772. -/
theorem cell16_meet : iter 29 307064237842 = iter 29 2763578140577 := by
  decide +kernel
/-- Cell 17 at j = 4067: u = 224419 + 4067*262144 = 1066364067, B = 614225702674, arrivals 228/171. -/
theorem cell17_arrivals :
    iter 228 614225702674 = 1 ∧ iter 171 5528031324065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614225702674 ↔ P 5528031324065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 614225702674 ≠ iter k 5528031324065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4067: u = 93347 + 4067*524288 = 2132372643, B = 1228246642450, arrivals 164/229. -/
theorem cell18_arrivals :
    iter 164 1228246642450 = 1 ∧ iter 229 11054219782049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228246642450 ↔ P 11054219782049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1228246642450 ≠ iter k 11054219782049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4067: u = 409824419 + 4067*452984832 = 1842699136163, B = 1061394702429970, arrivals 242/299. -/
theorem cell28_arrivals :
    iter 242 1061394702429970 = 1 ∧ iter 299 9552552321869729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061394702429970 ↔ P 9552552321869729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1061394702429970 ≠ iter k 9552552321869729 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 4067: [0, 4, 5, 7, 8, 9, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4685266 ≠ iter k 42167393 ∧
    iter k 74973970 ≠ iter k 674765729 ∧
    iter k 149927698 ≠ iter k 1349349281 ∧
    iter k 599723794 ≠ iter k 5397514145 ∧
    iter k 1199648530 ≠ iter k 10796836769 ∧
    iter k 2399203090 ≠ iter k 21592827809 ∧
    iter k 614225702674 ≠ iter k 5528031324065 ∧
    iter k 1228246642450 ≠ iter k 11054219782049 ∧
    iter k 1061394702429970 ≠ iter k 9552552321869729 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4067

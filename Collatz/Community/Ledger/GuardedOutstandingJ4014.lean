set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4014.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4014, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4014 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4014.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4014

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










/-- Cell 0 at j = 4014: u = 0 + 4014*2 = 8028, B = 4624210, arrivals 211/73. -/
theorem cell0_arrivals :
    iter 211 4624210 = 1 ∧ iter 73 41617889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4624210 ↔ P 41617889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 210, value 2. -/
theorem cell0_meet : iter 210 4624210 = iter 210 41617889 := by
  decide +kernel
/-- Cell 1 at j = 4014: u = 1 + 4014*4 = 16057, B = 9248914, arrivals 90/128. -/
theorem cell1_arrivals :
    iter 90 9248914 = 1 ∧ iter 128 83240225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9248914 ↔ P 83240225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9248914 = iter 127 83240225 := by
  decide +kernel
/-- Cell 2 at j = 4014: u = 7 + 4014*8 = 32119, B = 18500626, arrivals 224/124. -/
theorem cell2_arrivals :
    iter 224 18500626 = 1 ∧ iter 124 166505633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18500626 ↔ P 166505633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 223, value 2. -/
theorem cell2_meet : iter 223 18500626 = iter 223 166505633 := by
  decide +kernel
/-- Cell 3 at j = 4014: u = 11 + 4014*16 = 64235, B = 36999442, arrivals 92/214. -/
theorem cell3_arrivals :
    iter 92 36999442 = 1 ∧ iter 214 332994977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36999442 ↔ P 332994977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 213, value 2. -/
theorem cell3_meet : iter 213 36999442 = iter 213 332994977 := by
  decide +kernel
/-- Cell 4 at j = 4014: u = 19 + 4014*32 = 128467, B = 73997074, arrivals 77/93. -/
theorem cell4_arrivals :
    iter 77 73997074 = 1 ∧ iter 93 665973665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73997074 ↔ P 665973665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 92, value 2. -/
theorem cell4_meet : iter 92 73997074 = iter 92 665973665 := by
  decide +kernel
/-- Cell 5 at j = 4014: u = 3 + 4014*64 = 256899, B = 147973906, arrivals 143/132. -/
theorem cell5_arrivals :
    iter 143 147973906 = 1 ∧ iter 132 1331765153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147973906 ↔ P 1331765153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 147973906 ≠ iter k 1331765153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4014: u = 99 + 4014*128 = 513891, B = 296001298, arrivals 125/171. -/
theorem cell6_arrivals :
    iter 125 296001298 = 1 ∧ iter 171 2664011681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296001298 ↔ P 2664011681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 296001298 = iter 170 2664011681 := by
  decide +kernel
/-- Cell 7 at j = 4014: u = 35 + 4014*256 = 1027619, B = 591908626, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 591908626 = 1 ∧ iter 96 5327177633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591908626 ↔ P 5327177633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 6249836. -/
theorem cell7_meet : iter 24 591908626 = iter 24 5327177633 := by
  decide +kernel
/-- Cell 8 at j = 4014: u = 419 + 4014*512 = 2055587, B = 1184018194, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1184018194 = 1 ∧ iter 116 10656163745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184018194 ↔ P 10656163745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 133352453. -/
theorem cell8_meet : iter 19 1184018194 = iter 19 10656163745 := by
  decide +kernel
/-- Cell 9 at j = 4014: u = 675 + 4014*1024 = 4111011, B = 2367942418, arrivals 128/147. -/
theorem cell9_arrivals :
    iter 128 2367942418 = 1 ∧ iter 147 21311481761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2367942418 ↔ P 21311481761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2367942418 ≠ iter k 21311481761 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4014: u = 163 + 4014*2048 = 8220835, B = 4735201042, arrivals 83/202. -/
theorem cell10_arrivals :
    iter 83 4735201042 = 1 ∧ iter 202 42616809377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4735201042 ↔ P 42616809377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4735201042 ≠ iter k 42616809377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4014: u = 1187 + 4014*4096 = 16442531, B = 9470897938, arrivals 130/119. -/
theorem cell11_arrivals :
    iter 130 9470897938 = 1 ∧ iter 119 85238081441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9470897938 ↔ P 85238081441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9470897938 ≠ iter k 85238081441 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4014: u = 7331 + 4014*8192 = 32890019, B = 18944651026, arrivals 85/231. -/
theorem cell12_arrivals :
    iter 85 18944651026 = 1 ∧ iter 231 170501859233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18944651026 ↔ P 170501859233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 18944651026 = iter 230 170501859233 := by
  decide +kernel
/-- Cell 13 at j = 4014: u = 3235 + 4014*16384 = 65768611, B = 37882720018, arrivals 151/102. -/
theorem cell13_arrivals :
    iter 151 37882720018 = 1 ∧ iter 102 340944480161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37882720018 ↔ P 340944480161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37882720018 ≠ iter k 340944480161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4014: u = 11427 + 4014*32768 = 131542179, B = 75768295186, arrivals 103/168. -/
theorem cell14_arrivals :
    iter 103 75768295186 = 1 ∧ iter 168 681914656673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75768295186 ↔ P 681914656673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75768295186 ≠ iter k 681914656673 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4014: u = 27811 + 4014*131072 = 526150819, B = 303062871826, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 303062871826 = 1 ∧ iter 208 2727565846433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303062871826 ↔ P 2727565846433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 85, value 2571563. -/
theorem cell16_meet : iter 85 303062871826 = iter 85 2727565846433 := by
  decide +kernel
/-- Cell 17 at j = 4014: u = 224419 + 4014*262144 = 1052470435, B = 606222970642, arrivals 144/209. -/
theorem cell17_arrivals :
    iter 144 606222970642 = 1 ∧ iter 209 5456006735777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606222970642 ↔ P 5456006735777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 606222970642 ≠ iter k 5456006735777 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4014: u = 93347 + 4014*524288 = 2104585379, B = 1212241178386, arrivals 126/210. -/
theorem cell18_arrivals :
    iter 126 1212241178386 = 1 ∧ iter 210 10910170605473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1212241178386 ↔ P 10910170605473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 1212241178386 = iter 209 10910170605473 := by
  decide +kernel
/-- Cell 28 at j = 4014: u = 409824419 + 4014*452984832 = 1818690940067, B = 1047565981478674, arrivals 261/177. -/
theorem cell28_arrivals :
    iter 261 1047565981478674 = 1 ∧ iter 177 9428093833308065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047565981478674 ↔ P 9428093833308065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 1047565981478674 = iter 260 9428093833308065 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4014: [5, 9, 10, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 147973906 ≠ iter k 1331765153 ∧
    iter k 2367942418 ≠ iter k 21311481761 ∧
    iter k 4735201042 ≠ iter k 42616809377 ∧
    iter k 9470897938 ≠ iter k 85238081441 ∧
    iter k 37882720018 ≠ iter k 340944480161 ∧
    iter k 75768295186 ≠ iter k 681914656673 ∧
    iter k 606222970642 ≠ iter k 5456006735777 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4014

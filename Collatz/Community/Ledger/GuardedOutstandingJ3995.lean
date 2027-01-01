set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3995.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3995, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3995 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3995.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3995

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










/-- Cell 0 at j = 3995: u = 0 + 3995*2 = 7990, B = 4602322, arrivals 108/192. -/
theorem cell0_arrivals :
    iter 108 4602322 = 1 ∧ iter 192 41420897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4602322 ↔ P 41420897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 191, value 2. -/
theorem cell0_meet : iter 191 4602322 = iter 191 41420897 := by
  decide +kernel
/-- Cell 1 at j = 3995: u = 1 + 3995*4 = 15981, B = 9205138, arrivals 128/74. -/
theorem cell1_arrivals :
    iter 128 9205138 = 1 ∧ iter 74 82846241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9205138 ↔ P 82846241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9205138 = iter 127 82846241 := by
  decide +kernel
/-- Cell 2 at j = 3995: u = 7 + 3995*8 = 31967, B = 18413074, arrivals 110/124. -/
theorem cell2_arrivals :
    iter 110 18413074 = 1 ∧ iter 124 165717665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18413074 ↔ P 165717665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 18413074 = iter 123 165717665 := by
  decide +kernel
/-- Cell 3 at j = 3995: u = 11 + 3995*16 = 63931, B = 36824338, arrivals 103/214. -/
theorem cell3_arrivals :
    iter 103 36824338 = 1 ∧ iter 214 331419041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36824338 ↔ P 331419041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36824338 ≠ iter k 331419041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3995: u = 19 + 3995*32 = 127859, B = 73646866, arrivals 112/126. -/
theorem cell4_arrivals :
    iter 112 73646866 = 1 ∧ iter 126 662821793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73646866 ↔ P 662821793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 73646866 = iter 125 662821793 := by
  decide +kernel
/-- Cell 5 at j = 3995: u = 3 + 3995*64 = 255683, B = 147273490, arrivals 78/254. -/
theorem cell5_arrivals :
    iter 78 147273490 = 1 ∧ iter 254 1325461409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147273490 ↔ P 1325461409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 253, value 2. -/
theorem cell5_meet : iter 253 147273490 = iter 253 1325461409 := by
  decide +kernel
/-- Cell 6 at j = 3995: u = 99 + 3995*128 = 511459, B = 294600466, arrivals 114/106. -/
theorem cell6_arrivals :
    iter 114 294600466 = 1 ∧ iter 106 2651404193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294600466 ↔ P 2651404193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 294600466 = iter 113 2651404193 := by
  decide +kernel
/-- Cell 7 at j = 3995: u = 35 + 3995*256 = 1022755, B = 589106962, arrivals 161/115. -/
theorem cell7_arrivals :
    iter 161 589106962 = 1 ∧ iter 115 5301962657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589106962 ↔ P 5301962657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 160, value 2. -/
theorem cell7_meet : iter 160 589106962 = iter 160 5301962657 := by
  decide +kernel
/-- Cell 8 at j = 3995: u = 419 + 3995*512 = 2045859, B = 1178414866, arrivals 81/108. -/
theorem cell8_arrivals :
    iter 81 1178414866 = 1 ∧ iter 108 10605733793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1178414866 ↔ P 10605733793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1178414866 ≠ iter k 10605733793 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3995: u = 675 + 3995*1024 = 4091555, B = 2356735762, arrivals 155/215. -/
theorem cell9_arrivals :
    iter 155 2356735762 = 1 ∧ iter 215 21210621857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2356735762 ↔ P 21210621857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 214, value 2. -/
theorem cell9_meet : iter 214 2356735762 = iter 214 21210621857 := by
  decide +kernel
/-- Cell 10 at j = 3995: u = 163 + 3995*2048 = 8181923, B = 4712787730, arrivals 118/259. -/
theorem cell10_arrivals :
    iter 118 4712787730 = 1 ∧ iter 259 42415089569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4712787730 ↔ P 42415089569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4712787730 ≠ iter k 42415089569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3995: u = 1187 + 3995*4096 = 16364707, B = 9426071314, arrivals 165/133. -/
theorem cell11_arrivals :
    iter 165 9426071314 = 1 ∧ iter 133 84834641825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9426071314 ↔ P 84834641825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 9426071314 = iter 164 84834641825 := by
  decide +kernel
/-- Cell 12 at j = 3995: u = 7331 + 3995*8192 = 32734371, B = 18854997778, arrivals 307/150. -/
theorem cell12_arrivals :
    iter 307 18854997778 = 1 ∧ iter 150 169694980001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18854997778 ↔ P 169694980001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18854997778 ≠ iter k 169694980001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3995: u = 3235 + 3995*16384 = 65457315, B = 37703413522, arrivals 135/113. -/
theorem cell13_arrivals :
    iter 135 37703413522 = 1 ∧ iter 113 339330721697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37703413522 ↔ P 339330721697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 2. -/
theorem cell13_meet : iter 134 37703413522 = iter 134 339330721697 := by
  decide +kernel
/-- Cell 14 at j = 3995: u = 11427 + 3995*32768 = 130919587, B = 75409682194, arrivals 206/114. -/
theorem cell14_arrivals :
    iter 206 75409682194 = 1 ∧ iter 114 678687139745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75409682194 ↔ P 678687139745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 75409682194 = iter 205 678687139745 := by
  decide +kernel
/-- Cell 16 at j = 3995: u = 27811 + 3995*131072 = 523660451, B = 301628419858, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 301628419858 = 1 ∧ iter 138 2714655778721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301628419858 ↔ P 2714655778721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 597155501. -/
theorem cell16_meet : iter 28 301628419858 = iter 28 2714655778721 := by
  decide +kernel
/-- Cell 17 at j = 3995: u = 224419 + 3995*262144 = 1047489699, B = 603354066706, arrivals 139/266. -/
theorem cell17_arrivals :
    iter 139 603354066706 = 1 ∧ iter 266 5430186600353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603354066706 ↔ P 5430186600353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 603354066706 ≠ iter k 5430186600353 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3995: u = 93347 + 3995*524288 = 2094623907, B = 1206503370514, arrivals 140/156. -/
theorem cell18_arrivals :
    iter 140 1206503370514 = 1 ∧ iter 156 10858530334625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1206503370514 ↔ P 10858530334625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 1206503370514 = iter 155 10858530334625 := by
  decide +kernel
/-- Cell 28 at j = 3995: u = 409824419 + 3995*452984832 = 1810084228259, B = 1042608515477266, arrivals 123/123. -/
theorem cell28_arrivals :
    iter 123 1042608515477266 = 1 ∧ iter 123 9383476639295393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042608515477266 ↔ P 9383476639295393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 232476508964. -/
theorem cell28_meet : iter 47 1042608515477266 = iter 47 9383476639295393 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3995: [3, 8, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36824338 ≠ iter k 331419041 ∧
    iter k 1178414866 ≠ iter k 10605733793 ∧
    iter k 4712787730 ≠ iter k 42415089569 ∧
    iter k 18854997778 ≠ iter k 169694980001 ∧
    iter k 603354066706 ≠ iter k 5430186600353 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3995

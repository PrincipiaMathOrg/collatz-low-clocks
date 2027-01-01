set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2555.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2555, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2555 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2555.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2555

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










/-- Cell 0 at j = 2555: u = 0 + 2555*2 = 5110, B = 2943442, arrivals 66/66. -/
theorem cell0_arrivals :
    iter 66 2943442 = 1 ∧ iter 66 26490977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2943442 ↔ P 26490977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 7877. -/
theorem cell0_meet : iter 45 2943442 = iter 45 26490977 := by
  decide +kernel
/-- Cell 1 at j = 2555: u = 1 + 2555*4 = 10221, B = 5887378, arrivals 102/56. -/
theorem cell1_arrivals :
    iter 102 5887378 = 1 ∧ iter 56 52986401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5887378 ↔ P 52986401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 101, value 2. -/
theorem cell1_meet : iter 101 5887378 = iter 101 52986401 := by
  decide +kernel
/-- Cell 2 at j = 2555: u = 7 + 2555*8 = 20447, B = 11777554, arrivals 103/130. -/
theorem cell2_arrivals :
    iter 103 11777554 = 1 ∧ iter 130 105997985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11777554 ↔ P 105997985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11777554 ≠ iter k 105997985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2555: u = 11 + 2555*16 = 40891, B = 23553298, arrivals 123/245. -/
theorem cell3_arrivals :
    iter 123 23553298 = 1 ∧ iter 245 211979681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23553298 ↔ P 211979681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 244, value 2. -/
theorem cell3_meet : iter 244 23553298 = iter 244 211979681 := by
  decide +kernel
/-- Cell 4 at j = 2555: u = 19 + 2555*32 = 81779, B = 47104786, arrivals 70/189. -/
theorem cell4_arrivals :
    iter 70 47104786 = 1 ∧ iter 189 423943073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47104786 ↔ P 423943073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47104786 ≠ iter k 423943073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2555: u = 3 + 2555*64 = 163523, B = 94189330, arrivals 133/71. -/
theorem cell5_arrivals :
    iter 133 94189330 = 1 ∧ iter 71 847703969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94189330 ↔ P 847703969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 132, value 2. -/
theorem cell5_meet : iter 132 94189330 = iter 132 847703969 := by
  decide +kernel
/-- Cell 6 at j = 2555: u = 99 + 2555*128 = 327139, B = 188432146, arrivals 164/126. -/
theorem cell6_arrivals :
    iter 164 188432146 = 1 ∧ iter 126 1695889313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188432146 ↔ P 1695889313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 188432146 = iter 163 1695889313 := by
  decide +kernel
/-- Cell 7 at j = 2555: u = 35 + 2555*256 = 654115, B = 376770322, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 376770322 = 1 ∧ iter 108 3390932897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376770322 ↔ P 3390932897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 286433030. -/
theorem cell7_meet : iter 21 376770322 = iter 21 3390932897 := by
  decide +kernel
/-- Cell 8 at j = 2555: u = 419 + 2555*512 = 1308579, B = 753741586, arrivals 147/109. -/
theorem cell8_arrivals :
    iter 147 753741586 = 1 ∧ iter 109 6783674273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753741586 ↔ P 6783674273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 146, value 2. -/
theorem cell8_meet : iter 146 753741586 = iter 146 6783674273 := by
  decide +kernel
/-- Cell 9 at j = 2555: u = 675 + 2555*1024 = 2616995, B = 1507389202, arrivals 137/110. -/
theorem cell9_arrivals :
    iter 137 1507389202 = 1 ∧ iter 110 13566502817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1507389202 ↔ P 13566502817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1507389202 ≠ iter k 13566502817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2555: u = 163 + 2555*2048 = 5232803, B = 3014094610, arrivals 76/76. -/
theorem cell10_arrivals :
    iter 76 3014094610 = 1 ∧ iter 76 27126851489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3014094610 ↔ P 27126851489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 51, value 42005. -/
theorem cell10_meet : iter 51 3014094610 = iter 51 27126851489 := by
  decide +kernel
/-- Cell 11 at j = 2555: u = 1187 + 2555*4096 = 10466467, B = 6028685074, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 6028685074 = 1 ∧ iter 112 54258165665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6028685074 ↔ P 54258165665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 97, value 38. -/
theorem cell11_meet : iter 97 6028685074 = iter 97 54258165665 := by
  decide +kernel
/-- Cell 12 at j = 2555: u = 7331 + 2555*8192 = 20937891, B = 12060225298, arrivals 78/113. -/
theorem cell12_arrivals :
    iter 78 12060225298 = 1 ∧ iter 113 108542027681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12060225298 ↔ P 108542027681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12060225298 ≠ iter k 108542027681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2555: u = 3235 + 2555*16384 = 41864355, B = 24113868562, arrivals 179/255. -/
theorem cell13_arrivals :
    iter 179 24113868562 = 1 ∧ iter 255 217024817057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24113868562 ↔ P 217024817057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 254, value 2. -/
theorem cell13_meet : iter 254 24113868562 = iter 254 217024817057 := by
  decide +kernel
/-- Cell 14 at j = 2555: u = 11427 + 2555*32768 = 83733667, B = 48230592274, arrivals 180/115. -/
theorem cell14_arrivals :
    iter 180 48230592274 = 1 ∧ iter 115 434075330465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48230592274 ↔ P 434075330465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48230592274 ≠ iter k 434075330465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2555: u = 27811 + 2555*131072 = 334916771, B = 192912060178, arrivals 117/117. -/
theorem cell16_arrivals :
    iter 117 192912060178 = 1 ∧ iter 117 1736208541601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192912060178 ↔ P 1736208541601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 381921896. -/
theorem cell16_meet : iter 28 192912060178 = iter 28 1736208541601 := by
  decide +kernel
/-- Cell 17 at j = 2555: u = 224419 + 2555*262144 = 670002339, B = 385921347346, arrivals 145/202. -/
theorem cell17_arrivals :
    iter 145 385921347346 = 1 ∧ iter 202 3473292126113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385921347346 ↔ P 3473292126113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 385921347346 ≠ iter k 3473292126113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2555: u = 93347 + 2555*524288 = 1339649187, B = 771637931794, arrivals 184/119. -/
theorem cell18_arrivals :
    iter 184 771637931794 = 1 ∧ iter 119 6944741386145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771637931794 ↔ P 6944741386145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 771637931794 ≠ iter k 6944741386145 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2555: u = 409824419 + 2555*452984832 = 1157786070179, B = 666884776423186, arrivals 287/287. -/
theorem cell28_arrivals :
    iter 287 666884776423186 = 1 ∧ iter 287 6001962987808673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666884776423186 ↔ P 6001962987808673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 21196115903. -/
theorem cell28_meet : iter 72 666884776423186 = iter 72 6001962987808673 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2555: [2, 4, 9, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11777554 ≠ iter k 105997985 ∧
    iter k 47104786 ≠ iter k 423943073 ∧
    iter k 1507389202 ≠ iter k 13566502817 ∧
    iter k 12060225298 ≠ iter k 108542027681 ∧
    iter k 48230592274 ≠ iter k 434075330465 ∧
    iter k 385921347346 ≠ iter k 3473292126113 ∧
    iter k 771637931794 ≠ iter k 6944741386145 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2555

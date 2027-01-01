set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2931.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2931, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2931 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2931.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2931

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










/-- Cell 0 at j = 2931: u = 0 + 2931*2 = 5862, B = 3376594, arrivals 90/136. -/
theorem cell0_arrivals :
    iter 90 3376594 = 1 ∧ iter 136 30389345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3376594 ↔ P 30389345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3376594 = iter 135 30389345 := by
  decide +kernel
/-- Cell 1 at j = 2931: u = 1 + 2931*4 = 11725, B = 6753682, arrivals 229/75. -/
theorem cell1_arrivals :
    iter 229 6753682 = 1 ∧ iter 75 60783137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6753682 ↔ P 60783137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 228, value 2. -/
theorem cell1_meet : iter 228 6753682 = iter 228 60783137 := by
  decide +kernel
/-- Cell 2 at j = 2931: u = 7 + 2931*8 = 23455, B = 13510162, arrivals 108/165. -/
theorem cell2_arrivals :
    iter 108 13510162 = 1 ∧ iter 165 121591457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13510162 ↔ P 121591457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13510162 ≠ iter k 121591457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2931: u = 11 + 2931*16 = 46907, B = 27018514, arrivals 109/131. -/
theorem cell3_arrivals :
    iter 109 27018514 = 1 ∧ iter 131 243166625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27018514 ↔ P 243166625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 27018514 = iter 130 243166625 := by
  decide +kernel
/-- Cell 4 at j = 2931: u = 19 + 2931*32 = 93811, B = 54035218, arrivals 194/132. -/
theorem cell4_arrivals :
    iter 194 54035218 = 1 ∧ iter 132 486316961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54035218 ↔ P 486316961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 54035218 = iter 193 486316961 := by
  decide +kernel
/-- Cell 5 at j = 2931: u = 3 + 2931*64 = 187587, B = 108050194, arrivals 95/168. -/
theorem cell5_arrivals :
    iter 95 108050194 = 1 ∧ iter 168 972451745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108050194 ↔ P 972451745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108050194 ≠ iter k 972451745 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2931: u = 99 + 2931*128 = 375267, B = 216153874, arrivals 196/196. -/
theorem cell6_arrivals :
    iter 196 216153874 = 1 ∧ iter 196 1945384865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216153874 ↔ P 1945384865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 5777129. -/
theorem cell6_meet : iter 29 216153874 = iter 29 1945384865 := by
  decide +kernel
/-- Cell 7 at j = 2931: u = 35 + 2931*256 = 750371, B = 432213778, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 432213778 = 1 ∧ iter 97 3889924001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432213778 ↔ P 3889924001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 146036864. -/
theorem cell7_meet : iter 19 432213778 = iter 19 3889924001 := by
  decide +kernel
/-- Cell 8 at j = 2931: u = 419 + 2931*512 = 1501091, B = 864628498, arrivals 114/152. -/
theorem cell8_arrivals :
    iter 114 864628498 = 1 ∧ iter 152 7781656481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864628498 ↔ P 7781656481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 864628498 = iter 151 7781656481 := by
  decide +kernel
/-- Cell 9 at j = 2931: u = 675 + 2931*1024 = 3002019, B = 1729163026, arrivals 107/237. -/
theorem cell9_arrivals :
    iter 107 1729163026 = 1 ∧ iter 237 15562467233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1729163026 ↔ P 15562467233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 236, value 2. -/
theorem cell9_meet : iter 236 1729163026 = iter 236 15562467233 := by
  decide +kernel
/-- Cell 10 at j = 2931: u = 163 + 2931*2048 = 6002851, B = 3457642258, arrivals 138/211. -/
theorem cell10_arrivals :
    iter 138 3457642258 = 1 ∧ iter 211 31118780321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3457642258 ↔ P 31118780321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3457642258 ≠ iter k 31118780321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2931: u = 1187 + 2931*4096 = 12006563, B = 6915780370, arrivals 139/155. -/
theorem cell11_arrivals :
    iter 139 6915780370 = 1 ∧ iter 155 62242023329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6915780370 ↔ P 62242023329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 6915780370 = iter 154 62242023329 := by
  decide +kernel
/-- Cell 12 at j = 2931: u = 7331 + 2931*8192 = 24018083, B = 13834415890, arrivals 140/202. -/
theorem cell12_arrivals :
    iter 140 13834415890 = 1 ∧ iter 202 124509743009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13834415890 ↔ P 124509743009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 13834415890 = iter 201 124509743009 := by
  decide +kernel
/-- Cell 13 at j = 2931: u = 3235 + 2931*16384 = 48024739, B = 27662249746, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 27662249746 = 1 ∧ iter 157 248960247713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27662249746 ↔ P 248960247713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 97, value 1127945. -/
theorem cell13_meet : iter 97 27662249746 = iter 97 248960247713 := by
  decide +kernel
/-- Cell 14 at j = 2931: u = 11427 + 2931*32768 = 96054435, B = 55327354642, arrivals 204/142. -/
theorem cell14_arrivals :
    iter 204 55327354642 = 1 ∧ iter 142 497946191777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55327354642 ↔ P 497946191777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 55327354642 = iter 203 497946191777 := by
  decide +kernel
/-- Cell 16 at j = 2931: u = 27811 + 2931*131072 = 384199843, B = 221299109650, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 221299109650 = 1 ∧ iter 114 1991691986849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221299109650 ↔ P 1991691986849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 1478661014. -/
theorem cell16_meet : iter 31 221299109650 = iter 31 1991691986849 := by
  decide +kernel
/-- Cell 17 at j = 2931: u = 224419 + 2931*262144 = 768568483, B = 442695446290, arrivals 207/161. -/
theorem cell17_arrivals :
    iter 207 442695446290 = 1 ∧ iter 161 3984259016609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442695446290 ↔ P 3984259016609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 442695446290 = iter 206 3984259016609 := by
  decide +kernel
/-- Cell 18 at j = 2931: u = 93347 + 2931*524288 = 1536781475, B = 885186129682, arrivals 146/154. -/
theorem cell18_arrivals :
    iter 146 885186129682 = 1 ∧ iter 154 7966675167137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885186129682 ↔ P 7966675167137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 153, value 2. -/
theorem cell18_meet : iter 153 885186129682 = iter 153 7966675167137 := by
  decide +kernel
/-- Cell 28 at j = 2931: u = 409824419 + 2931*452984832 = 1328108367011, B = 764990419398418, arrivals 181/251. -/
theorem cell28_arrivals :
    iter 181 764990419398418 = 1 ∧ iter 251 6884913774585761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764990419398418 ↔ P 6884913774585761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 764990419398418 = iter 250 6884913774585761 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2931: [2, 5, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13510162 ≠ iter k 121591457 ∧
    iter k 108050194 ≠ iter k 972451745 ∧
    iter k 3457642258 ≠ iter k 31118780321 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ2931

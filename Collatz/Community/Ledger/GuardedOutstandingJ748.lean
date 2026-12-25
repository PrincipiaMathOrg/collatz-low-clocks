set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 748.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 748, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 748 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 748.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ748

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










/-- Cell 0 at j = 748: u = 0 + 748*2 = 1496, B = 861778, arrivals 42/134. -/
theorem cell0_arrivals :
    iter 42 861778 = 1 ∧ iter 134 7756001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861778 ↔ P 7756001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 133, value 2. -/
theorem cell0_meet : iter 133 861778 = iter 133 7756001 := by
  decide +kernel
/-- Cell 1 at j = 748: u = 1 + 748*4 = 2993, B = 1724050, arrivals 208/189. -/
theorem cell1_arrivals :
    iter 208 1724050 = 1 ∧ iter 189 15516449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1724050 ↔ P 15516449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1724050 ≠ iter k 15516449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 748: u = 7 + 748*8 = 5991, B = 3450898, arrivals 68/120. -/
theorem cell2_arrivals :
    iter 68 3450898 = 1 ∧ iter 120 31058081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3450898 ↔ P 31058081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 3450898 = iter 119 31058081 := by
  decide +kernel
/-- Cell 3 at j = 748: u = 11 + 748*16 = 11979, B = 6899986, arrivals 191/107. -/
theorem cell3_arrivals :
    iter 191 6899986 = 1 ∧ iter 107 62099873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6899986 ↔ P 62099873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 190, value 2. -/
theorem cell3_meet : iter 190 6899986 = iter 190 62099873 := by
  decide +kernel
/-- Cell 4 at j = 748: u = 19 + 748*32 = 23955, B = 13798162, arrivals 184/184. -/
theorem cell4_arrivals :
    iter 184 13798162 = 1 ∧ iter 184 124183457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13798162 ↔ P 124183457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 50, value 2523251. -/
theorem cell4_meet : iter 50 13798162 = iter 50 124183457 := by
  decide +kernel
/-- Cell 5 at j = 748: u = 3 + 748*64 = 47875, B = 27576082, arrivals 185/147. -/
theorem cell5_arrivals :
    iter 185 27576082 = 1 ∧ iter 147 248184737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27576082 ↔ P 248184737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 184, value 2. -/
theorem cell5_meet : iter 184 27576082 = iter 184 248184737 := by
  decide +kernel
/-- Cell 6 at j = 748: u = 99 + 748*128 = 95843, B = 55205650, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 55205650 = 1 ∧ iter 102 496850849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55205650 ↔ P 496850849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 6994856. -/
theorem cell6_meet : iter 22 55205650 = iter 22 496850849 := by
  decide +kernel
/-- Cell 7 at j = 748: u = 35 + 748*256 = 191523, B = 110317330, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 110317330 = 1 ∧ iter 111 992855969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110317330 ↔ P 992855969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11044190. -/
theorem cell7_meet : iter 16 110317330 = iter 16 992855969 := by
  decide +kernel
/-- Cell 8 at j = 748: u = 419 + 748*512 = 383395, B = 220835602, arrivals 131/66. -/
theorem cell8_arrivals :
    iter 131 220835602 = 1 ∧ iter 66 1987520417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220835602 ↔ P 1987520417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 220835602 ≠ iter k 1987520417 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 748: u = 675 + 748*1024 = 766627, B = 441577234, arrivals 113/105. -/
theorem cell9_arrivals :
    iter 113 441577234 = 1 ∧ iter 105 3974195105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441577234 ↔ P 3974195105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 2. -/
theorem cell9_meet : iter 112 441577234 = iter 112 3974195105 := by
  decide +kernel
/-- Cell 10 at j = 748: u = 163 + 748*2048 = 1532067, B = 882470674, arrivals 144/114. -/
theorem cell10_arrivals :
    iter 144 882470674 = 1 ∧ iter 114 7942236065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882470674 ↔ P 7942236065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 882470674 = iter 143 7942236065 := by
  decide +kernel
/-- Cell 11 at j = 748: u = 1187 + 748*4096 = 3064995, B = 1765437202, arrivals 161/115. -/
theorem cell11_arrivals :
    iter 161 1765437202 = 1 ∧ iter 115 15888934817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1765437202 ↔ P 15888934817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 1765437202 = iter 160 15888934817 := by
  decide +kernel
/-- Cell 12 at j = 748: u = 7331 + 748*8192 = 6134947, B = 3533729554, arrivals 108/135. -/
theorem cell12_arrivals :
    iter 108 3533729554 = 1 ∧ iter 135 31803565985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3533729554 ↔ P 31803565985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3533729554 ≠ iter k 31803565985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 748: u = 3235 + 748*16384 = 12258467, B = 7060877074, arrivals 174/239. -/
theorem cell13_arrivals :
    iter 174 7060877074 = 1 ∧ iter 239 63547893665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7060877074 ↔ P 63547893665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7060877074 ≠ iter k 63547893665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 748: u = 11427 + 748*32768 = 24521891, B = 14124609298, arrivals 221/175. -/
theorem cell14_arrivals :
    iter 221 14124609298 = 1 ∧ iter 175 127121483681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14124609298 ↔ P 127121483681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 220, value 2. -/
theorem cell14_meet : iter 220 14124609298 = iter 220 127121483681 := by
  decide +kernel
/-- Cell 16 at j = 748: u = 27811 + 748*131072 = 98069667, B = 56488128274, arrivals 223/242. -/
theorem cell16_arrivals :
    iter 223 56488128274 = 1 ∧ iter 242 508393154465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56488128274 ↔ P 508393154465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 56488128274 ≠ iter k 508393154465 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 748: u = 224419 + 748*262144 = 196308131, B = 113073483538, arrivals 121/224. -/
theorem cell17_arrivals :
    iter 121 113073483538 = 1 ∧ iter 224 1017661351841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113073483538 ↔ P 1017661351841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 113073483538 ≠ iter k 1017661351841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 748: u = 93347 + 748*524288 = 392260771, B = 225942204178, arrivals 122/244. -/
theorem cell18_arrivals :
    iter 122 225942204178 = 1 ∧ iter 244 2033479837601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225942204178 ↔ P 2033479837601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 225942204178 = iter 243 2033479837601 := by
  decide +kernel
/-- Cell 28 at j = 748: u = 409824419 + 748*452984832 = 339242478755, B = 195403667762962, arrivals 230/157. -/
theorem cell28_arrivals :
    iter 230 195403667762962 = 1 ∧ iter 157 1758633009866657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195403667762962 ↔ P 1758633009866657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 195403667762962 ≠ iter k 1758633009866657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 748: [1, 8, 12, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1724050 ≠ iter k 15516449 ∧
    iter k 220835602 ≠ iter k 1987520417 ∧
    iter k 3533729554 ≠ iter k 31803565985 ∧
    iter k 7060877074 ≠ iter k 63547893665 ∧
    iter k 56488128274 ≠ iter k 508393154465 ∧
    iter k 113073483538 ≠ iter k 1017661351841 ∧
    iter k 195403667762962 ≠ iter k 1758633009866657 :=
  ⟨cell1_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ748

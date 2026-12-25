set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1589.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1589, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1589 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1589.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1589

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










/-- Cell 0 at j = 1589: u = 0 + 1589*2 = 3178, B = 1830610, arrivals 113/132. -/
theorem cell0_arrivals :
    iter 113 1830610 = 1 ∧ iter 132 16475489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1830610 ↔ P 16475489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1830610 ≠ iter k 16475489 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1589: u = 1 + 1589*4 = 6357, B = 3661714, arrivals 114/141. -/
theorem cell1_arrivals :
    iter 114 3661714 = 1 ∧ iter 141 32955425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3661714 ↔ P 32955425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3661714 ≠ iter k 32955425 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1589: u = 7 + 1589*8 = 12719, B = 7326226, arrivals 115/142. -/
theorem cell2_arrivals :
    iter 115 7326226 = 1 ∧ iter 142 65936033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7326226 ↔ P 65936033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7326226 ≠ iter k 65936033 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1589: u = 11 + 1589*16 = 25435, B = 14650642, arrivals 154/154. -/
theorem cell3_arrivals :
    iter 154 14650642 = 1 ∧ iter 154 131855777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14650642 ↔ P 131855777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 587351. -/
theorem cell3_meet : iter 30 14650642 = iter 30 131855777 := by
  decide +kernel
/-- Cell 4 at j = 1589: u = 19 + 1589*32 = 50867, B = 29299474, arrivals 144/117. -/
theorem cell4_arrivals :
    iter 144 29299474 = 1 ∧ iter 117 263695265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29299474 ↔ P 263695265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29299474 ≠ iter k 263695265 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1589: u = 3 + 1589*64 = 101699, B = 58578706, arrivals 175/164. -/
theorem cell5_arrivals :
    iter 175 58578706 = 1 ∧ iter 164 527208353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58578706 ↔ P 527208353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 58578706 ≠ iter k 527208353 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1589: u = 99 + 1589*128 = 203491, B = 117210898, arrivals 149/146. -/
theorem cell6_arrivals :
    iter 149 117210898 = 1 ∧ iter 146 1054898081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117210898 ↔ P 1054898081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 117210898 ≠ iter k 1054898081 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1589: u = 35 + 1589*256 = 406819, B = 234327826, arrivals 101/139. -/
theorem cell7_arrivals :
    iter 101 234327826 = 1 ∧ iter 139 2108950433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234327826 ↔ P 2108950433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 138, value 2. -/
theorem cell7_meet : iter 138 234327826 = iter 138 2108950433 := by
  decide +kernel
/-- Cell 8 at j = 1589: u = 419 + 1589*512 = 813987, B = 468856594, arrivals 151/151. -/
theorem cell8_arrivals :
    iter 151 468856594 = 1 ∧ iter 151 4219709345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468856594 ↔ P 4219709345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 122, value 911. -/
theorem cell8_meet : iter 122 468856594 = iter 122 4219709345 := by
  decide +kernel
/-- Cell 9 at j = 1589: u = 675 + 1589*1024 = 1627811, B = 937619218, arrivals 160/87. -/
theorem cell9_arrivals :
    iter 160 937619218 = 1 ∧ iter 87 8438572961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937619218 ↔ P 8438572961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 937619218 ≠ iter k 8438572961 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1589: u = 163 + 1589*2048 = 3254435, B = 1874554642, arrivals 123/226. -/
theorem cell10_arrivals :
    iter 123 1874554642 = 1 ∧ iter 226 16870991777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1874554642 ↔ P 16870991777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1874554642 ≠ iter k 16870991777 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1589: u = 1187 + 1589*4096 = 6509731, B = 3749605138, arrivals 124/227. -/
theorem cell11_arrivals :
    iter 124 3749605138 = 1 ∧ iter 227 33746446241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3749605138 ↔ P 33746446241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3749605138 ≠ iter k 33746446241 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1589: u = 7331 + 1589*8192 = 13024419, B = 7502065426, arrivals 125/182. -/
theorem cell12_arrivals :
    iter 125 7502065426 = 1 ∧ iter 182 67518588833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7502065426 ↔ P 67518588833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7502065426 ≠ iter k 67518588833 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1589: u = 3235 + 1589*16384 = 26037411, B = 14997548818, arrivals 126/183. -/
theorem cell13_arrivals :
    iter 126 14997548818 = 1 ∧ iter 183 134977939361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14997548818 ↔ P 134977939361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14997548818 ≠ iter k 134977939361 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1589: u = 11427 + 1589*32768 = 52079779, B = 29997952786, arrivals 127/127. -/
theorem cell14_arrivals :
    iter 127 29997952786 = 1 ∧ iter 127 269981575073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29997952786 ↔ P 269981575073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 42279941. -/
theorem cell14_meet : iter 38 29997952786 = iter 38 269981575073 := by
  decide +kernel
/-- Cell 16 at j = 1589: u = 27811 + 1589*131072 = 208301219, B = 119981502226, arrivals 175/175. -/
theorem cell16_arrivals :
    iter 175 119981502226 = 1 ∧ iter 175 1079833520033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119981502226 ↔ P 1079833520033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 151, value 692. -/
theorem cell16_meet : iter 151 119981502226 = iter 151 1079833520033 := by
  decide +kernel
/-- Cell 17 at j = 1589: u = 224419 + 1589*262144 = 416771235, B = 240060231442, arrivals 160/217. -/
theorem cell17_arrivals :
    iter 160 240060231442 = 1 ∧ iter 217 2160542082977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240060231442 ↔ P 2160542082977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 240060231442 ≠ iter k 2160542082977 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1589: u = 93347 + 1589*524288 = 833186979, B = 479915699986, arrivals 234/215. -/
theorem cell18_arrivals :
    iter 234 479915699986 = 1 ∧ iter 215 4319241299873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479915699986 ↔ P 4319241299873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 479915699986 ≠ iter k 4319241299873 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1589: u = 409824419 + 1589*452984832 = 720202722467, B = 414836768141074, arrivals 163/163. -/
theorem cell28_arrivals :
    iter 163 414836768141074 = 1 ∧ iter 163 3733530913269665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414836768141074 ↔ P 3733530913269665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 48723530069. -/
theorem cell28_meet : iter 40 414836768141074 = iter 40 3733530913269665 := by
  decide +kernel
/-- The 13 opposite-parity cells at j = 1589: [0, 1, 2, 4, 5, 6, 9, 10, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1830610 ≠ iter k 16475489 ∧
    iter k 3661714 ≠ iter k 32955425 ∧
    iter k 7326226 ≠ iter k 65936033 ∧
    iter k 29299474 ≠ iter k 263695265 ∧
    iter k 58578706 ≠ iter k 527208353 ∧
    iter k 117210898 ≠ iter k 1054898081 ∧
    iter k 937619218 ≠ iter k 8438572961 ∧
    iter k 1874554642 ≠ iter k 16870991777 ∧
    iter k 3749605138 ≠ iter k 33746446241 ∧
    iter k 7502065426 ≠ iter k 67518588833 ∧
    iter k 14997548818 ≠ iter k 134977939361 ∧
    iter k 240060231442 ≠ iter k 2160542082977 ∧
    iter k 479915699986 ≠ iter k 4319241299873 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1589

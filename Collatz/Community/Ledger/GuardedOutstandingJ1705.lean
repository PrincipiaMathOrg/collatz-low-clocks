set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1705.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1705, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1705 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1705.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1705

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










/-- Cell 0 at j = 1705: u = 0 + 1705*2 = 3410, B = 1964242, arrivals 83/83. -/
theorem cell0_arrivals :
    iter 83 1964242 = 1 ∧ iter 83 17678177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1964242 ↔ P 17678177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 73, value 11. -/
theorem cell0_meet : iter 73 1964242 = iter 73 17678177 := by
  decide +kernel
/-- Cell 1 at j = 1705: u = 1 + 1705*4 = 6821, B = 3928978, arrivals 84/206. -/
theorem cell1_arrivals :
    iter 84 3928978 = 1 ∧ iter 206 35360801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3928978 ↔ P 35360801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 205, value 2. -/
theorem cell1_meet : iter 205 3928978 = iter 205 35360801 := by
  decide +kernel
/-- Cell 2 at j = 1705: u = 7 + 1705*8 = 13647, B = 7860754, arrivals 85/104. -/
theorem cell2_arrivals :
    iter 85 7860754 = 1 ∧ iter 104 70746785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7860754 ↔ P 70746785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7860754 ≠ iter k 70746785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1705: u = 11 + 1705*16 = 27291, B = 15719698, arrivals 105/189. -/
theorem cell3_arrivals :
    iter 105 15719698 = 1 ∧ iter 189 141477281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15719698 ↔ P 141477281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 188, value 2. -/
theorem cell3_meet : iter 188 15719698 = iter 188 141477281 := by
  decide +kernel
/-- Cell 4 at j = 1705: u = 19 + 1705*32 = 54579, B = 31437586, arrivals 144/71. -/
theorem cell4_arrivals :
    iter 144 31437586 = 1 ∧ iter 71 282938273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31437586 ↔ P 282938273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31437586 ≠ iter k 282938273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1705: u = 3 + 1705*64 = 109123, B = 62854930, arrivals 134/126. -/
theorem cell5_arrivals :
    iter 134 62854930 = 1 ∧ iter 126 565694369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62854930 ↔ P 565694369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 62854930 = iter 133 565694369 := by
  decide +kernel
/-- Cell 6 at j = 1705: u = 99 + 1705*128 = 218339, B = 125763346, arrivals 135/135. -/
theorem cell6_arrivals :
    iter 135 125763346 = 1 ∧ iter 135 1131870113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125763346 ↔ P 1131870113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 31869794. -/
theorem cell6_meet : iter 21 125763346 = iter 21 1131870113 := by
  decide +kernel
/-- Cell 7 at j = 1705: u = 35 + 1705*256 = 436515, B = 251432722, arrivals 136/136. -/
theorem cell7_arrivals :
    iter 136 251432722 = 1 ∧ iter 136 2262894497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251432722 ↔ P 2262894497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 37757495. -/
theorem cell7_meet : iter 17 251432722 = iter 17 2262894497 := by
  decide +kernel
/-- Cell 8 at j = 1705: u = 419 + 1705*512 = 873379, B = 503066386, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 503066386 = 1 ∧ iter 110 4527597473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503066386 ↔ P 4527597473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 28329437. -/
theorem cell8_meet : iter 20 503066386 = iter 20 4527597473 := by
  decide +kernel
/-- Cell 9 at j = 1705: u = 675 + 1705*1024 = 1746595, B = 1006038802, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 1006038802 = 1 ∧ iter 111 9054349217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006038802 ↔ P 9054349217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 28326791. -/
theorem cell9_meet : iter 21 1006038802 = iter 21 9054349217 := by
  decide +kernel
/-- Cell 10 at j = 1705: u = 163 + 1705*2048 = 3492003, B = 2011393810, arrivals 112/169. -/
theorem cell10_arrivals :
    iter 112 2011393810 = 1 ∧ iter 169 18102544289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2011393810 ↔ P 18102544289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2011393810 ≠ iter k 18102544289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1705: u = 1187 + 1705*4096 = 6984867, B = 4023283474, arrivals 113/67. -/
theorem cell11_arrivals :
    iter 113 4023283474 = 1 ∧ iter 67 36209551265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4023283474 ↔ P 36209551265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 112, value 2. -/
theorem cell11_meet : iter 112 4023283474 = iter 112 36209551265 := by
  decide +kernel
/-- Cell 12 at j = 1705: u = 7331 + 1705*8192 = 13974691, B = 8049422098, arrivals 141/144. -/
theorem cell12_arrivals :
    iter 141 8049422098 = 1 ∧ iter 144 72444798881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8049422098 ↔ P 72444798881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8049422098 ≠ iter k 72444798881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1705: u = 3235 + 1705*16384 = 27937955, B = 16092262162, arrivals 172/172. -/
theorem cell13_arrivals :
    iter 172 16092262162 = 1 ∧ iter 172 144830359457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16092262162 ↔ P 144830359457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 77, value 314603777. -/
theorem cell13_meet : iter 77 16092262162 = iter 77 144830359457 := by
  decide +kernel
/-- Cell 14 at j = 1705: u = 11427 + 1705*32768 = 55880867, B = 32187379474, arrivals 135/227. -/
theorem cell14_arrivals :
    iter 135 32187379474 = 1 ∧ iter 227 289686415265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32187379474 ↔ P 289686415265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 226, value 2. -/
theorem cell14_meet : iter 226 32187379474 = iter 226 289686415265 := by
  decide +kernel
/-- Cell 16 at j = 1705: u = 27811 + 1705*131072 = 223505571, B = 128739208978, arrivals 156/156. -/
theorem cell16_arrivals :
    iter 156 128739208978 = 1 ∧ iter 156 1158652880801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128739208978 ↔ P 1158652880801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 567668. -/
theorem cell16_meet : iter 59 128739208978 = iter 59 1158652880801 := by
  decide +kernel
/-- Cell 17 at j = 1705: u = 224419 + 1705*262144 = 447179939, B = 257575644946, arrivals 138/214. -/
theorem cell17_arrivals :
    iter 138 257575644946 = 1 ∧ iter 214 2318180804513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257575644946 ↔ P 2318180804513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 213, value 2. -/
theorem cell17_meet : iter 213 257575644946 = iter 213 2318180804513 := by
  decide +kernel
/-- Cell 18 at j = 1705: u = 93347 + 1705*524288 = 894004387, B = 514946526994, arrivals 101/280. -/
theorem cell18_arrivals :
    iter 101 514946526994 = 1 ∧ iter 280 4634518742945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514946526994 ↔ P 4634518742945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 514946526994 ≠ iter k 4634518742945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1705: u = 409824419 + 1705*452984832 = 772748962979, B = 445103402675986, arrivals 190/190. -/
theorem cell28_arrivals :
    iter 190 445103402675986 = 1 ∧ iter 190 4005930624083873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445103402675986 ↔ P 4005930624083873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 139409108606. -/
theorem cell28_meet : iter 37 445103402675986 = iter 37 4005930624083873 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1705: [2, 4, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7860754 ≠ iter k 70746785 ∧
    iter k 31437586 ≠ iter k 282938273 ∧
    iter k 2011393810 ≠ iter k 18102544289 ∧
    iter k 8049422098 ≠ iter k 72444798881 ∧
    iter k 514946526994 ≠ iter k 4634518742945 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1705

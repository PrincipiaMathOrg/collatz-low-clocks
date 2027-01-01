set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4120.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4120, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4120 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4120.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4120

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










/-- Cell 0 at j = 4120: u = 0 + 4120*2 = 8240, B = 4746322, arrivals 116/173. -/
theorem cell0_arrivals :
    iter 116 4746322 = 1 ∧ iter 173 42716897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4746322 ↔ P 42716897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4746322 ≠ iter k 42716897 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4120: u = 1 + 4120*4 = 16481, B = 9493138, arrivals 212/174. -/
theorem cell1_arrivals :
    iter 212 9493138 = 1 ∧ iter 174 85438241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9493138 ↔ P 85438241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 211, value 2. -/
theorem cell1_meet : iter 211 9493138 = iter 211 85438241 := by
  decide +kernel
/-- Cell 2 at j = 4120: u = 7 + 4120*8 = 32967, B = 18989074, arrivals 118/137. -/
theorem cell2_arrivals :
    iter 118 18989074 = 1 ∧ iter 137 170901665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18989074 ↔ P 170901665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18989074 ≠ iter k 170901665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4120: u = 11 + 4120*16 = 65931, B = 37976338, arrivals 157/138. -/
theorem cell3_arrivals :
    iter 157 37976338 = 1 ∧ iter 138 341787041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37976338 ↔ P 341787041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37976338 ≠ iter k 341787041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4120: u = 19 + 4120*32 = 131859, B = 75950866, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 75950866 = 1 ∧ iter 123 683557793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75950866 ↔ P 683557793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 9623387. -/
theorem cell4_meet : iter 22 75950866 = iter 22 683557793 := by
  decide +kernel
/-- Cell 5 at j = 4120: u = 3 + 4120*64 = 263683, B = 151881490, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 151881490 = 1 ∧ iter 140 1366933409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151881490 ↔ P 1366933409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 19244207. -/
theorem cell5_meet : iter 22 151881490 = iter 22 1366933409 := by
  decide +kernel
/-- Cell 6 at j = 4120: u = 99 + 4120*128 = 527459, B = 303816466, arrivals 141/206. -/
theorem cell6_arrivals :
    iter 141 303816466 = 1 ∧ iter 206 2734348193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303816466 ↔ P 2734348193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 303816466 ≠ iter k 2734348193 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4120: u = 35 + 4120*256 = 1054755, B = 607538962, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 607538962 = 1 ∧ iter 142 5467850657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607538962 ↔ P 5467850657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60822497. -/
theorem cell7_meet : iter 16 607538962 = iter 16 5467850657 := by
  decide +kernel
/-- Cell 8 at j = 4120: u = 419 + 4120*512 = 2109859, B = 1215278866, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1215278866 = 1 ∧ iter 146 10937509793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1215278866 ↔ P 10937509793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 91248833. -/
theorem cell8_meet : iter 18 1215278866 = iter 18 10937509793 := by
  decide +kernel
/-- Cell 9 at j = 4120: u = 675 + 4120*1024 = 4219555, B = 2430463762, arrivals 144/209. -/
theorem cell9_arrivals :
    iter 144 2430463762 = 1 ∧ iter 209 21874173857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2430463762 ↔ P 21874173857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2430463762 ≠ iter k 21874173857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4120: u = 163 + 4120*2048 = 8437923, B = 4860243730, arrivals 221/164. -/
theorem cell10_arrivals :
    iter 221 4860243730 = 1 ∧ iter 164 43742193569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4860243730 ↔ P 43742193569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4860243730 ≠ iter k 43742193569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4120: u = 1187 + 4120*4096 = 16876707, B = 9720983314, arrivals 211/211. -/
theorem cell11_arrivals :
    iter 211 9720983314 = 1 ∧ iter 211 87488849825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9720983314 ↔ P 87488849825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 10825499. -/
theorem cell11_meet : iter 32 9720983314 = iter 32 87488849825 := by
  decide +kernel
/-- Cell 12 at j = 4120: u = 7331 + 4120*8192 = 33758371, B = 19444821778, arrivals 131/204. -/
theorem cell12_arrivals :
    iter 131 19444821778 = 1 ∧ iter 204 175003396001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19444821778 ↔ P 175003396001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19444821778 ≠ iter k 175003396001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4120: u = 3235 + 4120*16384 = 67505315, B = 38883061522, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 38883061522 = 1 ∧ iter 151 349947553697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38883061522 ↔ P 349947553697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 75, value 337850642. -/
theorem cell13_meet : iter 75 38883061522 = iter 75 349947553697 := by
  decide +kernel
/-- Cell 14 at j = 4120: u = 11427 + 4120*32768 = 135015587, B = 77768978194, arrivals 149/214. -/
theorem cell14_arrivals :
    iter 149 77768978194 = 1 ∧ iter 214 699920803745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77768978194 ↔ P 699920803745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77768978194 ≠ iter k 699920803745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4120: u = 27811 + 4120*131072 = 540044451, B = 311065603858, arrivals 154/197. -/
theorem cell16_arrivals :
    iter 154 311065603858 = 1 ∧ iter 197 2799590434721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311065603858 ↔ P 2799590434721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 311065603858 ≠ iter k 2799590434721 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4120: u = 224419 + 4120*262144 = 1080257699, B = 622228434706, arrivals 171/152. -/
theorem cell17_arrivals :
    iter 171 622228434706 = 1 ∧ iter 152 5600055912353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622228434706 ↔ P 5600055912353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 622228434706 ≠ iter k 5600055912353 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4120: u = 93347 + 4120*524288 = 2160159907, B = 1244252106514, arrivals 88/256. -/
theorem cell18_arrivals :
    iter 88 1244252106514 = 1 ∧ iter 256 11198268958625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1244252106514 ↔ P 11198268958625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 255, value 2. -/
theorem cell18_meet : iter 255 1244252106514 = iter 255 11198268958625 := by
  decide +kernel
/-- Cell 28 at j = 4120: u = 409824419 + 4120*452984832 = 1866707332259, B = 1075223423381266, arrivals 207/139. -/
theorem cell28_arrivals :
    iter 207 1075223423381266 = 1 ∧ iter 139 9677010810431393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075223423381266 ↔ P 9677010810431393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 1075223423381266 = iter 206 9677010810431393 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 4120: [0, 2, 3, 6, 9, 10, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4746322 ≠ iter k 42716897 ∧
    iter k 18989074 ≠ iter k 170901665 ∧
    iter k 37976338 ≠ iter k 341787041 ∧
    iter k 303816466 ≠ iter k 2734348193 ∧
    iter k 2430463762 ≠ iter k 21874173857 ∧
    iter k 4860243730 ≠ iter k 43742193569 ∧
    iter k 19444821778 ≠ iter k 175003396001 ∧
    iter k 77768978194 ≠ iter k 699920803745 ∧
    iter k 311065603858 ≠ iter k 2799590434721 ∧
    iter k 622228434706 ≠ iter k 5600055912353 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4120

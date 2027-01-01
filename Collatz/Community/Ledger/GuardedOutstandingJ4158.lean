set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4158.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4158, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4158 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4158.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4158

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










/-- Cell 0 at j = 4158: u = 0 + 4158*2 = 8316, B = 4790098, arrivals 97/97. -/
theorem cell0_arrivals :
    iter 97 4790098 = 1 ∧ iter 97 43110881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4790098 ↔ P 43110881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 54, value 164243. -/
theorem cell0_meet : iter 54 4790098 = iter 54 43110881 := by
  decide +kernel
/-- Cell 1 at j = 4158: u = 1 + 4158*4 = 16633, B = 9580690, arrivals 101/128. -/
theorem cell1_arrivals :
    iter 101 9580690 = 1 ∧ iter 128 86226209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9580690 ↔ P 86226209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9580690 ≠ iter k 86226209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4158: u = 7 + 4158*8 = 33271, B = 19164178, arrivals 91/156. -/
theorem cell2_arrivals :
    iter 91 19164178 = 1 ∧ iter 156 172477601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19164178 ↔ P 172477601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19164178 ≠ iter k 172477601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4158: u = 11 + 4158*16 = 66539, B = 38326546, arrivals 92/195. -/
theorem cell3_arrivals :
    iter 92 38326546 = 1 ∧ iter 195 344938913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38326546 ↔ P 344938913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38326546 ≠ iter k 344938913 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4158: u = 19 + 4158*32 = 133075, B = 76651282, arrivals 69/153. -/
theorem cell4_arrivals :
    iter 69 76651282 = 1 ∧ iter 153 689861537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76651282 ↔ P 689861537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 76651282 = iter 152 689861537 := by
  decide +kernel
/-- Cell 5 at j = 4158: u = 3 + 4158*64 = 266115, B = 153282322, arrivals 102/102. -/
theorem cell5_arrivals :
    iter 102 153282322 = 1 ∧ iter 102 1379540897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153282322 ↔ P 1379540897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 10369937. -/
theorem cell5_meet : iter 34 153282322 = iter 34 1379540897 := by
  decide +kernel
/-- Cell 6 at j = 4158: u = 99 + 4158*128 = 532323, B = 306618130, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 306618130 = 1 ∧ iter 133 2759563169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306618130 ↔ P 2759563169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 76916. -/
theorem cell6_meet : iter 50 306618130 = iter 50 2759563169 := by
  decide +kernel
/-- Cell 7 at j = 4158: u = 35 + 4158*256 = 1064483, B = 613142290, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 613142290 = 1 ∧ iter 199 5518280609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613142290 ↔ P 5518280609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 81, value 27749. -/
theorem cell7_meet : iter 81 613142290 = iter 81 5518280609 := by
  decide +kernel
/-- Cell 8 at j = 4158: u = 419 + 4158*512 = 2129315, B = 1226485522, arrivals 273/273. -/
theorem cell8_arrivals :
    iter 273 1226485522 = 1 ∧ iter 273 11038369697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226485522 ↔ P 11038369697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 138135422. -/
theorem cell8_meet : iter 19 1226485522 = iter 19 11038369697 := by
  decide +kernel
/-- Cell 9 at j = 4158: u = 675 + 4158*1024 = 4258467, B = 2452877074, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 2452877074 = 1 ∧ iter 158 22075893665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2452877074 ↔ P 22075893665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 5348. -/
theorem cell9_meet : iter 125 2452877074 = iter 125 22075893665 := by
  decide +kernel
/-- Cell 10 at j = 4158: u = 163 + 4158*2048 = 8515747, B = 4905070354, arrivals 156/183. -/
theorem cell10_arrivals :
    iter 156 4905070354 = 1 ∧ iter 183 44145633185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4905070354 ↔ P 44145633185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4905070354 ≠ iter k 44145633185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4158: u = 1187 + 4158*4096 = 17032355, B = 9810636562, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 9810636562 = 1 ∧ iter 160 88295729057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9810636562 ↔ P 88295729057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 2768600. -/
theorem cell11_meet : iter 53 9810636562 = iter 53 88295729057 := by
  decide +kernel
/-- Cell 12 at j = 4158: u = 7331 + 4158*8192 = 34069667, B = 19624128274, arrivals 177/161. -/
theorem cell12_arrivals :
    iter 177 19624128274 = 1 ∧ iter 161 176617154465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19624128274 ↔ P 176617154465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 19624128274 = iter 176 176617154465 := by
  decide +kernel
/-- Cell 13 at j = 4158: u = 3235 + 4158*16384 = 68127907, B = 39241674514, arrivals 205/224. -/
theorem cell13_arrivals :
    iter 205 39241674514 = 1 ∧ iter 224 353175070625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39241674514 ↔ P 353175070625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39241674514 ≠ iter k 353175070625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4158: u = 11427 + 4158*32768 = 136260771, B = 78486204178, arrivals 163/103. -/
theorem cell14_arrivals :
    iter 163 78486204178 = 1 ∧ iter 103 706375837601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78486204178 ↔ P 706375837601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 78486204178 = iter 162 706375837601 := by
  decide +kernel
/-- Cell 16 at j = 4158: u = 27811 + 4158*131072 = 545025187, B = 313934507794, arrivals 189/254. -/
theorem cell16_arrivals :
    iter 189 313934507794 = 1 ∧ iter 254 2825410570145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313934507794 ↔ P 2825410570145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 313934507794 ≠ iter k 2825410570145 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4158: u = 224419 + 4158*262144 = 1090219171, B = 627966242578, arrivals 209/217. -/
theorem cell17_arrivals :
    iter 209 627966242578 = 1 ∧ iter 217 5651696183201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627966242578 ↔ P 5651696183201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 627966242578 = iter 216 5651696183201 := by
  decide +kernel
/-- Cell 18 at j = 4158: u = 93347 + 4158*524288 = 2180082851, B = 1255727722258, arrivals 229/229. -/
theorem cell18_arrivals :
    iter 229 1255727722258 = 1 ∧ iter 229 11301549500321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1255727722258 ↔ P 11301549500321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 69, value 35477129. -/
theorem cell18_meet : iter 69 1255727722258 = iter 69 11301549500321 := by
  decide +kernel
/-- Cell 28 at j = 4158: u = 409824419 + 4158*452984832 = 1883920755875, B = 1085138355384082, arrivals 172/158. -/
theorem cell28_arrivals :
    iter 172 1085138355384082 = 1 ∧ iter 158 9766245198456737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085138355384082 ↔ P 9766245198456737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 171, value 2. -/
theorem cell28_meet : iter 171 1085138355384082 = iter 171 9766245198456737 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4158: [1, 2, 3, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9580690 ≠ iter k 86226209 ∧
    iter k 19164178 ≠ iter k 172477601 ∧
    iter k 38326546 ≠ iter k 344938913 ∧
    iter k 4905070354 ≠ iter k 44145633185 ∧
    iter k 39241674514 ≠ iter k 353175070625 ∧
    iter k 313934507794 ≠ iter k 2825410570145 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ4158

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1551.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1551, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1551 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1551.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1551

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










/-- Cell 0 at j = 1551: u = 0 + 1551*2 = 3102, B = 1786834, arrivals 67/116. -/
theorem cell0_arrivals :
    iter 67 1786834 = 1 ∧ iter 116 16081505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1786834 ↔ P 16081505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1786834 ≠ iter k 16081505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1551: u = 1 + 1551*4 = 6205, B = 3574162, arrivals 125/125. -/
theorem cell1_arrivals :
    iter 125 3574162 = 1 ∧ iter 125 32167457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3574162 ↔ P 32167457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 1196. -/
theorem cell1_meet : iter 48 3574162 = iter 48 32167457 := by
  decide +kernel
/-- Cell 2 at j = 1551: u = 7 + 1551*8 = 12415, B = 7151122, arrivals 83/83. -/
theorem cell2_arrivals :
    iter 83 7151122 = 1 ∧ iter 83 64360097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7151122 ↔ P 64360097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 50, value 435905. -/
theorem cell2_meet : iter 50 7151122 = iter 50 64360097 := by
  decide +kernel
/-- Cell 3 at j = 1551: u = 11 + 1551*16 = 24827, B = 14300434, arrivals 154/173. -/
theorem cell3_arrivals :
    iter 154 14300434 = 1 ∧ iter 173 128703905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14300434 ↔ P 128703905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14300434 ≠ iter k 128703905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1551: u = 19 + 1551*32 = 49651, B = 28599058, arrivals 55/101. -/
theorem cell4_arrivals :
    iter 55 28599058 = 1 ∧ iter 101 257391521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28599058 ↔ P 257391521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 100, value 2. -/
theorem cell4_meet : iter 100 28599058 = iter 100 257391521 := by
  decide +kernel
/-- Cell 5 at j = 1551: u = 3 + 1551*64 = 99267, B = 57177874, arrivals 129/129. -/
theorem cell5_arrivals :
    iter 129 57177874 = 1 ∧ iter 129 514600865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57177874 ↔ P 514600865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 305984. -/
theorem cell5_meet : iter 44 57177874 = iter 44 514600865 := by
  decide +kernel
/-- Cell 6 at j = 1551: u = 99 + 1551*128 = 198627, B = 114409234, arrivals 160/122. -/
theorem cell6_arrivals :
    iter 160 114409234 = 1 ∧ iter 122 1029683105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114409234 ↔ P 1029683105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 114409234 = iter 159 1029683105 := by
  decide +kernel
/-- Cell 7 at j = 1551: u = 35 + 1551*256 = 397091, B = 228724498, arrivals 177/177. -/
theorem cell7_arrivals :
    iter 177 228724498 = 1 ∧ iter 177 2058520481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228724498 ↔ P 2058520481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 51521123. -/
theorem cell7_meet : iter 18 228724498 = iter 18 2058520481 := by
  decide +kernel
/-- Cell 8 at j = 1551: u = 419 + 1551*512 = 794531, B = 457649938, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 457649938 = 1 ∧ iter 124 4118849441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457649938 ↔ P 4118849441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 112, value 416. -/
theorem cell8_meet : iter 112 457649938 = iter 112 4118849441 := by
  decide +kernel
/-- Cell 9 at j = 1551: u = 675 + 1551*1024 = 1588899, B = 915205906, arrivals 179/179. -/
theorem cell9_arrivals :
    iter 179 915205906 = 1 ∧ iter 179 8236853153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915205906 ↔ P 8236853153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 88, value 26210. -/
theorem cell9_meet : iter 88 915205906 = iter 88 8236853153 := by
  decide +kernel
/-- Cell 10 at j = 1551: u = 163 + 1551*2048 = 3176611, B = 1829728018, arrivals 107/126. -/
theorem cell10_arrivals :
    iter 107 1829728018 = 1 ∧ iter 126 16467552161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1829728018 ↔ P 16467552161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1829728018 ≠ iter k 16467552161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1551: u = 1187 + 1551*4096 = 6354083, B = 3659951890, arrivals 108/181. -/
theorem cell11_arrivals :
    iter 108 3659951890 = 1 ∧ iter 181 32939567009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3659951890 ↔ P 32939567009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3659951890 ≠ iter k 32939567009 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1551: u = 7331 + 1551*8192 = 12713123, B = 7322758930, arrivals 163/201. -/
theorem cell12_arrivals :
    iter 163 7322758930 = 1 ∧ iter 201 65904830369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7322758930 ↔ P 65904830369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 200, value 2. -/
theorem cell12_meet : iter 200 7322758930 = iter 200 65904830369 := by
  decide +kernel
/-- Cell 13 at j = 1551: u = 3235 + 1551*16384 = 25414819, B = 14638935826, arrivals 183/129. -/
theorem cell13_arrivals :
    iter 183 14638935826 = 1 ∧ iter 129 131750422433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14638935826 ↔ P 131750422433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 182, value 2. -/
theorem cell13_meet : iter 182 14638935826 = iter 182 131750422433 := by
  decide +kernel
/-- Cell 14 at j = 1551: u = 11427 + 1551*32768 = 50834595, B = 29280726802, arrivals 184/241. -/
theorem cell14_arrivals :
    iter 184 29280726802 = 1 ∧ iter 241 263526541217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29280726802 ↔ P 263526541217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29280726802 ≠ iter k 263526541217 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1551: u = 27811 + 1551*131072 = 203320483, B = 117112598290, arrivals 129/121. -/
theorem cell16_arrivals :
    iter 129 117112598290 = 1 ∧ iter 121 1054013384609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117112598290 ↔ P 1054013384609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 2. -/
theorem cell16_meet : iter 128 117112598290 = iter 128 1054013384609 := by
  decide +kernel
/-- Cell 17 at j = 1551: u = 224419 + 1551*262144 = 406809763, B = 234322423570, arrivals 233/187. -/
theorem cell17_arrivals :
    iter 233 234322423570 = 1 ∧ iter 187 2108901812129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234322423570 ↔ P 2108901812129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 232, value 2. -/
theorem cell17_meet : iter 232 234322423570 = iter 232 2108901812129 := by
  decide +kernel
/-- Cell 18 at j = 1551: u = 93347 + 1551*524288 = 813264035, B = 468440084242, arrivals 188/123. -/
theorem cell18_arrivals :
    iter 188 468440084242 = 1 ∧ iter 123 4215960758177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468440084242 ↔ P 4215960758177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 468440084242 ≠ iter k 4215960758177 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1551: u = 409824419 + 1551*452984832 = 702989298851, B = 404921836138258, arrivals 277/201. -/
theorem cell28_arrivals :
    iter 277 404921836138258 = 1 ∧ iter 201 3644296525244321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404921836138258 ↔ P 3644296525244321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 276, value 2. -/
theorem cell28_meet : iter 276 404921836138258 = iter 276 3644296525244321 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1551: [0, 3, 10, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1786834 ≠ iter k 16081505 ∧
    iter k 14300434 ≠ iter k 128703905 ∧
    iter k 1829728018 ≠ iter k 16467552161 ∧
    iter k 3659951890 ≠ iter k 32939567009 ∧
    iter k 29280726802 ≠ iter k 263526541217 ∧
    iter k 468440084242 ≠ iter k 4215960758177 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1551

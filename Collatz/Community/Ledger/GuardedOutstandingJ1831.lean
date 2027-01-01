set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1831.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1831, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1831 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1831.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1831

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










/-- Cell 0 at j = 1831: u = 0 + 1831*2 = 3662, B = 2109394, arrivals 175/102. -/
theorem cell0_arrivals :
    iter 175 2109394 = 1 ∧ iter 102 18984545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2109394 ↔ P 18984545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2109394 ≠ iter k 18984545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1831: u = 1 + 1831*4 = 7325, B = 4219282, arrivals 111/76. -/
theorem cell1_arrivals :
    iter 111 4219282 = 1 ∧ iter 76 37973537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4219282 ↔ P 37973537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4219282 ≠ iter k 37973537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1831: u = 7 + 1831*8 = 14655, B = 8441362, arrivals 142/142. -/
theorem cell2_arrivals :
    iter 142 8441362 = 1 ∧ iter 142 75972257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8441362 ↔ P 75972257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 22331. -/
theorem cell2_meet : iter 110 8441362 = iter 110 75972257 := by
  decide +kernel
/-- Cell 3 at j = 1831: u = 11 + 1831*16 = 29307, B = 16880914, arrivals 105/178. -/
theorem cell3_arrivals :
    iter 105 16880914 = 1 ∧ iter 178 151928225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16880914 ↔ P 151928225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16880914 ≠ iter k 151928225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1831: u = 19 + 1831*32 = 58611, B = 33760018, arrivals 114/114. -/
theorem cell4_arrivals :
    iter 114 33760018 = 1 ∧ iter 114 303840161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33760018 ↔ P 303840161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 108, value 20. -/
theorem cell4_meet : iter 108 33760018 = iter 108 303840161 := by
  decide +kernel
/-- Cell 5 at j = 1831: u = 3 + 1831*64 = 117187, B = 67499794, arrivals 142/123. -/
theorem cell5_arrivals :
    iter 142 67499794 = 1 ∧ iter 123 607498145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67499794 ↔ P 607498145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67499794 ≠ iter k 607498145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1831: u = 99 + 1831*128 = 234467, B = 135053074, arrivals 143/108. -/
theorem cell6_arrivals :
    iter 143 135053074 = 1 ∧ iter 108 1215477665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135053074 ↔ P 1215477665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 135053074 ≠ iter k 1215477665 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1831: u = 35 + 1831*256 = 468771, B = 270012178, arrivals 182/182. -/
theorem cell7_arrivals :
    iter 182 270012178 = 1 ∧ iter 182 2430109601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270012178 ↔ P 2430109601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 42, value 214067. -/
theorem cell7_meet : iter 42 270012178 = iter 42 2430109601 := by
  decide +kernel
/-- Cell 8 at j = 1831: u = 419 + 1831*512 = 937891, B = 540225298, arrivals 183/126. -/
theorem cell8_arrivals :
    iter 183 540225298 = 1 ∧ iter 126 4862027681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540225298 ↔ P 4862027681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 540225298 ≠ iter k 4862027681 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1831: u = 675 + 1831*1024 = 1875619, B = 1080356626, arrivals 146/222. -/
theorem cell9_arrivals :
    iter 146 1080356626 = 1 ∧ iter 222 9723209633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080356626 ↔ P 9723209633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 221, value 2. -/
theorem cell9_meet : iter 221 1080356626 = iter 221 9723209633 := by
  decide +kernel
/-- Cell 10 at j = 1831: u = 163 + 1831*2048 = 3750051, B = 2160029458, arrivals 185/147. -/
theorem cell10_arrivals :
    iter 185 2160029458 = 1 ∧ iter 147 19440265121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2160029458 ↔ P 19440265121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 184, value 2. -/
theorem cell10_meet : iter 184 2160029458 = iter 184 19440265121 := by
  decide +kernel
/-- Cell 11 at j = 1831: u = 1187 + 1831*4096 = 7500963, B = 4320554770, arrivals 86/151. -/
theorem cell11_arrivals :
    iter 86 4320554770 = 1 ∧ iter 151 38884992929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4320554770 ↔ P 38884992929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4320554770 ≠ iter k 38884992929 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1831: u = 7331 + 1831*8192 = 15006883, B = 8643964690, arrivals 195/114. -/
theorem cell12_arrivals :
    iter 195 8643964690 = 1 ∧ iter 114 77795682209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8643964690 ↔ P 77795682209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8643964690 ≠ iter k 77795682209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1831: u = 3235 + 1831*16384 = 30002339, B = 17281347346, arrivals 207/226. -/
theorem cell13_arrivals :
    iter 207 17281347346 = 1 ∧ iter 226 155532126113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17281347346 ↔ P 155532126113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17281347346 ≠ iter k 155532126113 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1831: u = 11427 + 1831*32768 = 60009635, B = 34565549842, arrivals 197/154. -/
theorem cell14_arrivals :
    iter 197 34565549842 = 1 ∧ iter 154 311089948577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34565549842 ↔ P 311089948577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34565549842 ≠ iter k 311089948577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1831: u = 27811 + 1831*131072 = 240020643, B = 138251890450, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 138251890450 = 1 ∧ iter 118 1244267014049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138251890450 ↔ P 1244267014049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 205280417. -/
theorem cell16_meet : iter 30 138251890450 = iter 30 1244267014049 := by
  decide +kernel
/-- Cell 17 at j = 1831: u = 224419 + 1831*262144 = 480210083, B = 276601007890, arrivals 135/200. -/
theorem cell17_arrivals :
    iter 135 276601007890 = 1 ∧ iter 200 2489409071009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276601007890 ↔ P 2489409071009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 276601007890 ≠ iter k 2489409071009 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1831: u = 93347 + 1831*524288 = 960064675, B = 552997252882, arrivals 193/193. -/
theorem cell18_arrivals :
    iter 193 552997252882 = 1 ∧ iter 193 4976975275937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552997252882 ↔ P 4976975275937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 115, value 776. -/
theorem cell18_meet : iter 115 552997252882 = iter 115 4976975275937 := by
  decide +kernel
/-- Cell 28 at j = 1831: u = 409824419 + 1831*452984832 = 829825051811, B = 477979229843218, arrivals 163/179. -/
theorem cell28_arrivals :
    iter 163 477979229843218 = 1 ∧ iter 179 4301813068588961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477979229843218 ↔ P 4301813068588961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 178, value 2. -/
theorem cell28_meet : iter 178 477979229843218 = iter 178 4301813068588961 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 1831: [0, 1, 3, 5, 6, 8, 11, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2109394 ≠ iter k 18984545 ∧
    iter k 4219282 ≠ iter k 37973537 ∧
    iter k 16880914 ≠ iter k 151928225 ∧
    iter k 67499794 ≠ iter k 607498145 ∧
    iter k 135053074 ≠ iter k 1215477665 ∧
    iter k 540225298 ≠ iter k 4862027681 ∧
    iter k 4320554770 ≠ iter k 38884992929 ∧
    iter k 8643964690 ≠ iter k 77795682209 ∧
    iter k 17281347346 ≠ iter k 155532126113 ∧
    iter k 34565549842 ≠ iter k 311089948577 ∧
    iter k 276601007890 ≠ iter k 2489409071009 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1831

set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3980.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3980, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3980 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3980.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3980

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










/-- Cell 0 at j = 3980: u = 0 + 3980*2 = 7960, B = 4585042, arrivals 89/192. -/
theorem cell0_arrivals :
    iter 89 4585042 = 1 ∧ iter 192 41265377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4585042 ↔ P 41265377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4585042 ≠ iter k 41265377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3980: u = 1 + 3980*4 = 15921, B = 9170578, arrivals 193/212. -/
theorem cell1_arrivals :
    iter 193 9170578 = 1 ∧ iter 212 82535201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9170578 ↔ P 82535201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9170578 ≠ iter k 82535201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3980: u = 7 + 3980*8 = 31847, B = 18343954, arrivals 129/94. -/
theorem cell2_arrivals :
    iter 129 18343954 = 1 ∧ iter 94 165095585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18343954 ↔ P 165095585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18343954 ≠ iter k 165095585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3980: u = 11 + 3980*16 = 63691, B = 36686098, arrivals 195/111. -/
theorem cell3_arrivals :
    iter 195 36686098 = 1 ∧ iter 111 330174881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36686098 ↔ P 330174881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 36686098 = iter 194 330174881 := by
  decide +kernel
/-- Cell 4 at j = 3980: u = 19 + 3980*32 = 127379, B = 73370386, arrivals 150/150. -/
theorem cell4_arrivals :
    iter 150 73370386 = 1 ∧ iter 150 660333473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73370386 ↔ P 660333473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 326828. -/
theorem cell4_meet : iter 30 73370386 = iter 30 660333473 := by
  decide +kernel
/-- Cell 5 at j = 3980: u = 3 + 3980*64 = 254723, B = 146720530, arrivals 132/97. -/
theorem cell5_arrivals :
    iter 132 146720530 = 1 ∧ iter 97 1320484769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146720530 ↔ P 1320484769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 146720530 ≠ iter k 1320484769 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3980: u = 99 + 3980*128 = 509539, B = 293494546, arrivals 209/209. -/
theorem cell6_arrivals :
    iter 209 293494546 = 1 ∧ iter 209 2641450913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293494546 ↔ P 2641450913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 16527710. -/
theorem cell6_meet : iter 20 293494546 = iter 20 2641450913 := by
  decide +kernel
/-- Cell 7 at j = 3980: u = 35 + 3980*256 = 1018915, B = 586895122, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 586895122 = 1 ∧ iter 134 5282056097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586895122 ↔ P 5282056097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58755782. -/
theorem cell7_meet : iter 16 586895122 = iter 16 5282056097 := by
  decide +kernel
/-- Cell 8 at j = 3980: u = 419 + 3980*512 = 2038179, B = 1173991186, arrivals 192/154. -/
theorem cell8_arrivals :
    iter 192 1173991186 = 1 ∧ iter 154 10565920673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1173991186 ↔ P 10565920673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 191, value 2. -/
theorem cell8_meet : iter 191 1173991186 = iter 191 10565920673 := by
  decide +kernel
/-- Cell 9 at j = 3980: u = 675 + 3980*1024 = 4076195, B = 2347888402, arrivals 239/136. -/
theorem cell9_arrivals :
    iter 239 2347888402 = 1 ∧ iter 136 21130995617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2347888402 ↔ P 21130995617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2347888402 ≠ iter k 21130995617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3980: u = 163 + 3980*2048 = 8151203, B = 4695093010, arrivals 99/118. -/
theorem cell10_arrivals :
    iter 99 4695093010 = 1 ∧ iter 118 42255837089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4695093010 ↔ P 42255837089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4695093010 ≠ iter k 42255837089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3980: u = 1187 + 3980*4096 = 16303267, B = 9390681874, arrivals 203/138. -/
theorem cell11_arrivals :
    iter 203 9390681874 = 1 ∧ iter 138 84516136865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9390681874 ↔ P 84516136865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9390681874 ≠ iter k 84516136865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3980: u = 7331 + 3980*8192 = 32611491, B = 18784218898, arrivals 139/166. -/
theorem cell12_arrivals :
    iter 139 18784218898 = 1 ∧ iter 166 169057970081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18784218898 ↔ P 169057970081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18784218898 ≠ iter k 169057970081 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3980: u = 3235 + 3980*16384 = 65211555, B = 37561855762, arrivals 205/205. -/
theorem cell13_arrivals :
    iter 205 37561855762 = 1 ∧ iter 205 338056701857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37561855762 ↔ P 338056701857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 74, value 8058548. -/
theorem cell13_meet : iter 74 37561855762 = iter 74 338056701857 := by
  decide +kernel
/-- Cell 14 at j = 3980: u = 11427 + 3980*32768 = 130428067, B = 75126566674, arrivals 141/206. -/
theorem cell14_arrivals :
    iter 141 75126566674 = 1 ∧ iter 206 676139100065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75126566674 ↔ P 676139100065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75126566674 ≠ iter k 676139100065 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3980: u = 27811 + 3980*131072 = 521694371, B = 300495957778, arrivals 143/124. -/
theorem cell16_arrivals :
    iter 143 300495957778 = 1 ∧ iter 124 2704463620001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300495957778 ↔ P 2704463620001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 300495957778 ≠ iter k 2704463620001 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3980: u = 224419 + 3980*262144 = 1043557539, B = 601089142546, arrivals 109/144. -/
theorem cell17_arrivals :
    iter 109 601089142546 = 1 ∧ iter 144 5409802282913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601089142546 ↔ P 5409802282913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 601089142546 ≠ iter k 5409802282913 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3980: u = 93347 + 3980*524288 = 2086759587, B = 1201973522194, arrivals 126/145. -/
theorem cell18_arrivals :
    iter 126 1201973522194 = 1 ∧ iter 145 10817761699745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1201973522194 ↔ P 10817761699745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1201973522194 ≠ iter k 10817761699745 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3980: u = 409824419 + 3980*452984832 = 1803289455779, B = 1038694726528786, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 1038694726528786 = 1 ∧ iter 215 9348252538759073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038694726528786 ↔ P 9348252538759073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 274493426474. -/
theorem cell28_meet : iter 42 1038694726528786 = iter 42 9348252538759073 := by
  decide +kernel
/-- The 12 opposite-parity cells at j = 3980: [0, 1, 2, 5, 9, 10, 11, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4585042 ≠ iter k 41265377 ∧
    iter k 9170578 ≠ iter k 82535201 ∧
    iter k 18343954 ≠ iter k 165095585 ∧
    iter k 146720530 ≠ iter k 1320484769 ∧
    iter k 2347888402 ≠ iter k 21130995617 ∧
    iter k 4695093010 ≠ iter k 42255837089 ∧
    iter k 9390681874 ≠ iter k 84516136865 ∧
    iter k 18784218898 ≠ iter k 169057970081 ∧
    iter k 75126566674 ≠ iter k 676139100065 ∧
    iter k 300495957778 ≠ iter k 2704463620001 ∧
    iter k 601089142546 ≠ iter k 5409802282913 ∧
    iter k 1201973522194 ≠ iter k 10817761699745 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3980

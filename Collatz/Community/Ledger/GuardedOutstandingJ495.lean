set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 495.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 495, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 495 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 495.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ495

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










/-- Cell 0 at j = 495: u = 0 + 495*2 = 990, B = 570322, arrivals 116/54. -/
theorem cell0_arrivals :
    iter 116 570322 = 1 ∧ iter 54 5132897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570322 ↔ P 5132897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 570322 = iter 115 5132897 := by
  decide +kernel
/-- Cell 1 at j = 495: u = 1 + 495*4 = 1981, B = 1141138, arrivals 44/87. -/
theorem cell1_arrivals :
    iter 44 1141138 = 1 ∧ iter 87 10270241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141138 ↔ P 10270241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1141138 ≠ iter k 10270241 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 495: u = 7 + 495*8 = 3967, B = 2285074, arrivals 164/164. -/
theorem cell2_arrivals :
    iter 164 2285074 = 1 ∧ iter 164 20565665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2285074 ↔ P 20565665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 95, value 125. -/
theorem cell2_meet : iter 95 2285074 = iter 95 20565665 := by
  decide +kernel
/-- Cell 3 at j = 495: u = 11 + 495*16 = 7931, B = 4568338, arrivals 146/81. -/
theorem cell3_arrivals :
    iter 146 4568338 = 1 ∧ iter 81 41115041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4568338 ↔ P 41115041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4568338 ≠ iter k 41115041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 495: u = 19 + 495*32 = 15859, B = 9134866, arrivals 147/93. -/
theorem cell4_arrivals :
    iter 147 9134866 = 1 ∧ iter 93 82213793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9134866 ↔ P 82213793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 9134866 = iter 146 82213793 := by
  decide +kernel
/-- Cell 5 at j = 495: u = 3 + 495*64 = 31683, B = 18249490, arrivals 94/110. -/
theorem cell5_arrivals :
    iter 94 18249490 = 1 ∧ iter 110 164245409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18249490 ↔ P 164245409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 109, value 2. -/
theorem cell5_meet : iter 109 18249490 = iter 109 164245409 := by
  decide +kernel
/-- Cell 6 at j = 495: u = 99 + 495*128 = 63459, B = 36552466, arrivals 60/60. -/
theorem cell6_arrivals :
    iter 60 36552466 = 1 ∧ iter 60 328972193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36552466 ↔ P 328972193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 1302581. -/
theorem cell6_meet : iter 27 36552466 = iter 27 328972193 := by
  decide +kernel
/-- Cell 7 at j = 495: u = 35 + 495*256 = 126755, B = 73010962, arrivals 66/66. -/
theorem cell7_arrivals :
    iter 66 73010962 = 1 ∧ iter 66 657098657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73010962 ↔ P 657098657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 16446017. -/
theorem cell7_meet : iter 18 73010962 = iter 18 657098657 := by
  decide +kernel
/-- Cell 8 at j = 495: u = 419 + 495*512 = 253859, B = 146222866, arrivals 170/113. -/
theorem cell8_arrivals :
    iter 170 146222866 = 1 ∧ iter 113 1316005793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146222866 ↔ P 1316005793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 146222866 ≠ iter k 1316005793 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 495: u = 675 + 495*1024 = 507555, B = 292351762, arrivals 152/114. -/
theorem cell9_arrivals :
    iter 152 292351762 = 1 ∧ iter 114 2631165857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292351762 ↔ P 2631165857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 151, value 2. -/
theorem cell9_meet : iter 151 292351762 = iter 151 2631165857 := by
  decide +kernel
/-- Cell 10 at j = 495: u = 163 + 495*2048 = 1013923, B = 584019730, arrivals 126/237. -/
theorem cell10_arrivals :
    iter 126 584019730 = 1 ∧ iter 237 5256177569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584019730 ↔ P 5256177569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 584019730 ≠ iter k 5256177569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 495: u = 1187 + 495*4096 = 2028707, B = 1168535314, arrivals 154/154. -/
theorem cell11_arrivals :
    iter 154 1168535314 = 1 ∧ iter 154 10516817825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168535314 ↔ P 10516817825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 82442. -/
theorem cell11_meet : iter 55 1168535314 = iter 55 10516817825 := by
  decide +kernel
/-- Cell 12 at j = 495: u = 7331 + 495*8192 = 4062371, B = 2339925778, arrivals 163/155. -/
theorem cell12_arrivals :
    iter 163 2339925778 = 1 ∧ iter 155 21059332001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2339925778 ↔ P 21059332001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 2339925778 = iter 162 21059332001 := by
  decide +kernel
/-- Cell 13 at j = 495: u = 3235 + 495*16384 = 8113315, B = 4673269522, arrivals 129/137. -/
theorem cell13_arrivals :
    iter 129 4673269522 = 1 ∧ iter 137 42059425697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4673269522 ↔ P 42059425697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 136, value 2. -/
theorem cell13_meet : iter 136 4673269522 = iter 136 42059425697 := by
  decide +kernel
/-- Cell 14 at j = 495: u = 11427 + 495*32768 = 16231587, B = 9349394194, arrivals 157/122. -/
theorem cell14_arrivals :
    iter 157 9349394194 = 1 ∧ iter 122 84144547745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9349394194 ↔ P 84144547745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9349394194 ≠ iter k 84144547745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 495: u = 27811 + 495*131072 = 64908451, B = 37387267858, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 37387267858 = 1 ∧ iter 124 336485410721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37387267858 ↔ P 336485410721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 8336459. -/
theorem cell16_meet : iter 47 37387267858 = iter 47 336485410721 := by
  decide +kernel
/-- Cell 17 at j = 495: u = 224419 + 495*262144 = 129985699, B = 74871762706, arrivals 206/179. -/
theorem cell17_arrivals :
    iter 206 74871762706 = 1 ∧ iter 179 673845864353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74871762706 ↔ P 673845864353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 74871762706 ≠ iter k 673845864353 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 495: u = 93347 + 495*524288 = 259615907, B = 149538762514, arrivals 199/142. -/
theorem cell18_arrivals :
    iter 199 149538762514 = 1 ∧ iter 142 1345848862625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149538762514 ↔ P 1345848862625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 149538762514 ≠ iter k 1345848862625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 495: u = 409824419 + 495*452984832 = 224637316259, B = 129391094165266, arrivals 334/185. -/
theorem cell28_arrivals :
    iter 334 129391094165266 = 1 ∧ iter 185 1164519847487393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129391094165266 ↔ P 1164519847487393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 129391094165266 ≠ iter k 1164519847487393 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 495: [1, 3, 8, 10, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1141138 ≠ iter k 10270241 ∧
    iter k 4568338 ≠ iter k 41115041 ∧
    iter k 146222866 ≠ iter k 1316005793 ∧
    iter k 584019730 ≠ iter k 5256177569 ∧
    iter k 9349394194 ≠ iter k 84144547745 ∧
    iter k 74871762706 ≠ iter k 673845864353 ∧
    iter k 149538762514 ≠ iter k 1345848862625 ∧
    iter k 129391094165266 ≠ iter k 1164519847487393 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ495

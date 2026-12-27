set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 706.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 706, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 706 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 706.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ706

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










/-- Cell 0 at j = 706: u = 0 + 706*2 = 1412, B = 813394, arrivals 153/142. -/
theorem cell0_arrivals :
    iter 153 813394 = 1 ∧ iter 142 7320545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813394 ↔ P 7320545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 813394 ≠ iter k 7320545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 706: u = 1 + 706*4 = 2825, B = 1627282, arrivals 116/46. -/
theorem cell1_arrivals :
    iter 116 1627282 = 1 ∧ iter 46 14645537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1627282 ↔ P 14645537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 1627282 = iter 115 14645537 := by
  decide +kernel
/-- Cell 2 at j = 706: u = 7 + 706*8 = 5655, B = 3257362, arrivals 71/136. -/
theorem cell2_arrivals :
    iter 71 3257362 = 1 ∧ iter 136 29316257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3257362 ↔ P 29316257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3257362 ≠ iter k 29316257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 706: u = 11 + 706*16 = 11307, B = 6512914, arrivals 48/80. -/
theorem cell3_arrivals :
    iter 48 6512914 = 1 ∧ iter 80 58616225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6512914 ↔ P 58616225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 79, value 2. -/
theorem cell3_meet : iter 79 6512914 = iter 79 58616225 := by
  decide +kernel
/-- Cell 4 at j = 706: u = 19 + 706*32 = 22611, B = 13024018, arrivals 119/119. -/
theorem cell4_arrivals :
    iter 119 13024018 = 1 ∧ iter 119 117216161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13024018 ↔ P 117216161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 330419. -/
theorem cell4_meet : iter 37 13024018 = iter 37 117216161 := by
  decide +kernel
/-- Cell 5 at j = 706: u = 3 + 706*64 = 45187, B = 26027794, arrivals 158/158. -/
theorem cell5_arrivals :
    iter 158 26027794 = 1 ∧ iter 158 234250145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26027794 ↔ P 234250145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 89, value 125. -/
theorem cell5_meet : iter 89 26027794 = iter 89 234250145 := by
  decide +kernel
/-- Cell 6 at j = 706: u = 99 + 706*128 = 90467, B = 52109074, arrivals 105/83. -/
theorem cell6_arrivals :
    iter 105 52109074 = 1 ∧ iter 83 468981665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52109074 ↔ P 468981665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 104, value 2. -/
theorem cell6_meet : iter 104 52109074 = iter 104 468981665 := by
  decide +kernel
/-- Cell 7 at j = 706: u = 35 + 706*256 = 180771, B = 104124178, arrivals 106/149. -/
theorem cell7_arrivals :
    iter 106 104124178 = 1 ∧ iter 149 937117601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104124178 ↔ P 937117601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 104124178 ≠ iter k 937117601 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 706: u = 419 + 706*512 = 361891, B = 208449298, arrivals 134/85. -/
theorem cell8_arrivals :
    iter 134 208449298 = 1 ∧ iter 85 1876043681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208449298 ↔ P 1876043681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 208449298 ≠ iter k 1876043681 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 706: u = 675 + 706*1024 = 723619, B = 416804626, arrivals 89/154. -/
theorem cell9_arrivals :
    iter 89 416804626 = 1 ∧ iter 154 3751241633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416804626 ↔ P 3751241633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 416804626 ≠ iter k 3751241633 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 706: u = 163 + 706*2048 = 1446051, B = 832925458, arrivals 171/163. -/
theorem cell10_arrivals :
    iter 171 832925458 = 1 ∧ iter 163 7496329121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832925458 ↔ P 7496329121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 832925458 = iter 170 7496329121 := by
  decide +kernel
/-- Cell 11 at j = 706: u = 1187 + 706*4096 = 2892963, B = 1666346770, arrivals 145/107. -/
theorem cell11_arrivals :
    iter 145 1666346770 = 1 ∧ iter 107 14997120929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1666346770 ↔ P 14997120929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 2. -/
theorem cell11_meet : iter 144 1666346770 = iter 144 14997120929 := by
  decide +kernel
/-- Cell 12 at j = 706: u = 7331 + 706*8192 = 5790883, B = 3335548690, arrivals 127/230. -/
theorem cell12_arrivals :
    iter 127 3335548690 = 1 ∧ iter 230 30019938209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3335548690 ↔ P 30019938209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3335548690 ≠ iter k 30019938209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 706: u = 3235 + 706*16384 = 11570339, B = 6664515346, arrivals 109/212. -/
theorem cell13_arrivals :
    iter 109 6664515346 = 1 ∧ iter 212 59980638113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6664515346 ↔ P 59980638113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6664515346 ≠ iter k 59980638113 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 706: u = 11427 + 706*32768 = 23145635, B = 13331885842, arrivals 156/156. -/
theorem cell14_arrivals :
    iter 156 13331885842 = 1 ∧ iter 156 119986972577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13331885842 ↔ P 119986972577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 105, value 2126. -/
theorem cell14_meet : iter 105 13331885842 = iter 105 119986972577 := by
  decide +kernel
/-- Cell 16 at j = 706: u = 27811 + 706*131072 = 92564643, B = 53317234450, arrivals 112/61. -/
theorem cell16_arrivals :
    iter 112 53317234450 = 1 ∧ iter 61 479855110049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53317234450 ↔ P 479855110049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 53317234450 ≠ iter k 479855110049 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 706: u = 224419 + 706*262144 = 185298083, B = 106731695890, arrivals 178/235. -/
theorem cell17_arrivals :
    iter 178 106731695890 = 1 ∧ iter 235 960585263009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106731695890 ↔ P 960585263009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 106731695890 ≠ iter k 960585263009 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 706: u = 93347 + 706*524288 = 370240675, B = 213258628882, arrivals 163/163. -/
theorem cell18_arrivals :
    iter 163 213258628882 = 1 ∧ iter 163 1919327659937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213258628882 ↔ P 1919327659937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 90273593. -/
theorem cell18_meet : iter 54 213258628882 = iter 54 1919327659937 := by
  decide +kernel
/-- Cell 28 at j = 706: u = 409824419 + 706*452984832 = 320217115811, B = 184445058707218, arrivals 138/187. -/
theorem cell28_arrivals :
    iter 138 184445058707218 = 1 ∧ iter 187 1660005528364961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184445058707218 ↔ P 1660005528364961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 184445058707218 ≠ iter k 1660005528364961 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 706: [0, 2, 7, 8, 9, 12, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 813394 ≠ iter k 7320545 ∧
    iter k 3257362 ≠ iter k 29316257 ∧
    iter k 104124178 ≠ iter k 937117601 ∧
    iter k 208449298 ≠ iter k 1876043681 ∧
    iter k 416804626 ≠ iter k 3751241633 ∧
    iter k 3335548690 ≠ iter k 30019938209 ∧
    iter k 6664515346 ≠ iter k 59980638113 ∧
    iter k 53317234450 ≠ iter k 479855110049 ∧
    iter k 106731695890 ≠ iter k 960585263009 ∧
    iter k 184445058707218 ≠ iter k 1660005528364961 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ706

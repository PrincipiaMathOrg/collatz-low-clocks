set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1645.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1645, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1645 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1645.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1645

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










/-- Cell 0 at j = 1645: u = 0 + 1645*2 = 3290, B = 1895122, arrivals 140/102. -/
theorem cell0_arrivals :
    iter 140 1895122 = 1 ∧ iter 102 17056097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1895122 ↔ P 17056097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 1895122 = iter 139 17056097 := by
  decide +kernel
/-- Cell 1 at j = 1645: u = 1 + 1645*4 = 6581, B = 3790738, arrivals 133/133. -/
theorem cell1_arrivals :
    iter 133 3790738 = 1 ∧ iter 133 34116641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3790738 ↔ P 34116641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 192341. -/
theorem cell1_meet : iter 36 3790738 = iter 36 34116641 := by
  decide +kernel
/-- Cell 2 at j = 1645: u = 7 + 1645*8 = 13167, B = 7584274, arrivals 72/115. -/
theorem cell2_arrivals :
    iter 72 7584274 = 1 ∧ iter 115 68258465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7584274 ↔ P 68258465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7584274 ≠ iter k 68258465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1645: u = 11 + 1645*16 = 26331, B = 15166738, arrivals 73/73. -/
theorem cell3_arrivals :
    iter 73 15166738 = 1 ∧ iter 73 136500641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15166738 ↔ P 136500641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 720641. -/
theorem cell3_meet : iter 25 15166738 = iter 25 136500641 := by
  decide +kernel
/-- Cell 4 at j = 1645: u = 19 + 1645*32 = 52659, B = 30331666, arrivals 155/74. -/
theorem cell4_arrivals :
    iter 155 30331666 = 1 ∧ iter 74 272984993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30331666 ↔ P 272984993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30331666 ≠ iter k 272984993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1645: u = 3 + 1645*64 = 105283, B = 60643090, arrivals 107/145. -/
theorem cell5_arrivals :
    iter 107 60643090 = 1 ∧ iter 145 545787809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60643090 ↔ P 545787809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 60643090 = iter 144 545787809 := by
  decide +kernel
/-- Cell 6 at j = 1645: u = 99 + 1645*128 = 210659, B = 121339666, arrivals 157/119. -/
theorem cell6_arrivals :
    iter 157 121339666 = 1 ∧ iter 119 1092056993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121339666 ↔ P 1092056993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 156, value 2. -/
theorem cell6_meet : iter 156 121339666 = iter 156 1092056993 := by
  decide +kernel
/-- Cell 7 at j = 1645: u = 35 + 1645*256 = 421155, B = 242585362, arrivals 185/147. -/
theorem cell7_arrivals :
    iter 185 242585362 = 1 ∧ iter 147 2183268257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242585362 ↔ P 2183268257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 184, value 2. -/
theorem cell7_meet : iter 184 242585362 = iter 184 2183268257 := by
  decide +kernel
/-- Cell 8 at j = 1645: u = 419 + 1645*512 = 842659, B = 485371666, arrivals 78/159. -/
theorem cell8_arrivals :
    iter 78 485371666 = 1 ∧ iter 159 4368344993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485371666 ↔ P 4368344993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 485371666 ≠ iter k 4368344993 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1645: u = 675 + 1645*1024 = 1685155, B = 970649362, arrivals 160/95. -/
theorem cell9_arrivals :
    iter 160 970649362 = 1 ∧ iter 95 8735844257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970649362 ↔ P 8735844257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 970649362 ≠ iter k 8735844257 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1645: u = 163 + 1645*2048 = 3369123, B = 1940614930, arrivals 180/169. -/
theorem cell10_arrivals :
    iter 180 1940614930 = 1 ∧ iter 169 17465534369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1940614930 ↔ P 17465534369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1940614930 ≠ iter k 17465534369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1645: u = 1187 + 1645*4096 = 6739107, B = 3881725714, arrivals 113/181. -/
theorem cell11_arrivals :
    iter 113 3881725714 = 1 ∧ iter 181 34935531425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3881725714 ↔ P 34935531425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 3881725714 = iter 180 34935531425 := by
  decide +kernel
/-- Cell 12 at j = 1645: u = 7331 + 1645*8192 = 13483171, B = 7766306578, arrivals 125/255. -/
theorem cell12_arrivals :
    iter 125 7766306578 = 1 ∧ iter 255 69896759201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7766306578 ↔ P 69896759201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 254, value 2. -/
theorem cell12_meet : iter 254 7766306578 = iter 254 69896759201 := by
  decide +kernel
/-- Cell 13 at j = 1645: u = 3235 + 1645*16384 = 26954915, B = 15526031122, arrivals 172/153. -/
theorem cell13_arrivals :
    iter 172 15526031122 = 1 ∧ iter 153 139734280097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15526031122 ↔ P 139734280097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15526031122 ≠ iter k 139734280097 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1645: u = 11427 + 1645*32768 = 53914787, B = 31054917394, arrivals 268/184. -/
theorem cell14_arrivals :
    iter 268 31054917394 = 1 ∧ iter 184 279494256545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31054917394 ↔ P 279494256545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 267, value 2. -/
theorem cell14_meet : iter 267 31054917394 = iter 267 279494256545 := by
  decide +kernel
/-- Cell 16 at j = 1645: u = 27811 + 1645*131072 = 215641251, B = 124209360658, arrivals 118/102. -/
theorem cell16_arrivals :
    iter 118 124209360658 = 1 ∧ iter 102 1117884245921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124209360658 ↔ P 1117884245921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 117, value 2. -/
theorem cell16_meet : iter 117 124209360658 = iter 117 1117884245921 := by
  decide +kernel
/-- Cell 17 at j = 1645: u = 224419 + 1645*262144 = 431451299, B = 248515948306, arrivals 87/122. -/
theorem cell17_arrivals :
    iter 87 248515948306 = 1 ∧ iter 122 2236643534753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248515948306 ↔ P 2236643534753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 248515948306 ≠ iter k 2236643534753 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1645: u = 93347 + 1645*524288 = 862547107, B = 496827133714, arrivals 104/169. -/
theorem cell18_arrivals :
    iter 104 496827133714 = 1 ∧ iter 169 4471444203425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496827133714 ↔ P 4471444203425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 496827133714 ≠ iter k 4471444203425 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1645: u = 409824419 + 1645*452984832 = 745569873059, B = 429448246882066, arrivals 193/266. -/
theorem cell28_arrivals :
    iter 193 429448246882066 = 1 ∧ iter 266 3865034221938593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429448246882066 ↔ P 3865034221938593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 429448246882066 ≠ iter k 3865034221938593 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1645: [2, 4, 8, 9, 10, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7584274 ≠ iter k 68258465 ∧
    iter k 30331666 ≠ iter k 272984993 ∧
    iter k 485371666 ≠ iter k 4368344993 ∧
    iter k 970649362 ≠ iter k 8735844257 ∧
    iter k 1940614930 ≠ iter k 17465534369 ∧
    iter k 15526031122 ≠ iter k 139734280097 ∧
    iter k 248515948306 ≠ iter k 2236643534753 ∧
    iter k 496827133714 ≠ iter k 4471444203425 ∧
    iter k 429448246882066 ≠ iter k 3865034221938593 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1645

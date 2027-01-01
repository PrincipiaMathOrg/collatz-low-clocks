set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3965.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3965, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3965 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3965.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3965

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










/-- Cell 0 at j = 3965: u = 0 + 3965*2 = 7930, B = 4567762, arrivals 146/127. -/
theorem cell0_arrivals :
    iter 146 4567762 = 1 ∧ iter 127 41109857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4567762 ↔ P 41109857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4567762 ≠ iter k 41109857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3965: u = 1 + 3965*4 = 15861, B = 9136018, arrivals 112/204. -/
theorem cell1_arrivals :
    iter 112 9136018 = 1 ∧ iter 204 82224161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9136018 ↔ P 82224161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 203, value 2. -/
theorem cell1_meet : iter 203 9136018 = iter 203 82224161 := by
  decide +kernel
/-- Cell 2 at j = 3965: u = 7 + 3965*8 = 31727, B = 18274834, arrivals 113/148. -/
theorem cell2_arrivals :
    iter 113 18274834 = 1 ∧ iter 148 164473505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18274834 ↔ P 164473505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18274834 ≠ iter k 164473505 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3965: u = 11 + 3965*16 = 63451, B = 36547858, arrivals 187/92. -/
theorem cell3_arrivals :
    iter 187 36547858 = 1 ∧ iter 92 328930721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36547858 ↔ P 328930721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36547858 ≠ iter k 328930721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3965: u = 19 + 3965*32 = 126899, B = 73093906, arrivals 234/112. -/
theorem cell4_arrivals :
    iter 234 73093906 = 1 ∧ iter 112 657845153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73093906 ↔ P 657845153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 233, value 2. -/
theorem cell4_meet : iter 233 73093906 = iter 233 657845153 := by
  decide +kernel
/-- Cell 5 at j = 3965: u = 3 + 3965*64 = 253763, B = 146167570, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 146167570 = 1 ∧ iter 116 1315508129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146167570 ↔ P 1315508129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 11719829. -/
theorem cell5_meet : iter 29 146167570 = iter 29 1315508129 := by
  decide +kernel
/-- Cell 6 at j = 3965: u = 99 + 3965*128 = 507619, B = 292388626, arrivals 114/117. -/
theorem cell6_arrivals :
    iter 114 292388626 = 1 ∧ iter 117 2631497633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292388626 ↔ P 2631497633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 292388626 ≠ iter k 2631497633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3965: u = 35 + 3965*256 = 1015075, B = 584683282, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 584683282 = 1 ∧ iter 180 5262149537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584683282 ↔ P 5262149537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 32, value 5860046. -/
theorem cell7_meet : iter 32 584683282 = iter 32 5262149537 := by
  decide +kernel
/-- Cell 8 at j = 3965: u = 419 + 3965*512 = 2030499, B = 1169567506, arrivals 116/135. -/
theorem cell8_arrivals :
    iter 116 1169567506 = 1 ∧ iter 135 10526107553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169567506 ↔ P 10526107553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1169567506 ≠ iter k 10526107553 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3965: u = 675 + 3965*1024 = 4060835, B = 2339041042, arrivals 120/163. -/
theorem cell9_arrivals :
    iter 120 2339041042 = 1 ∧ iter 163 21051369377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2339041042 ↔ P 21051369377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2339041042 ≠ iter k 21051369377 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3965: u = 163 + 3965*2048 = 8120483, B = 4677398290, arrivals 183/121. -/
theorem cell10_arrivals :
    iter 183 4677398290 = 1 ∧ iter 121 42096584609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4677398290 ↔ P 42096584609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4677398290 = iter 182 42096584609 := by
  decide +kernel
/-- Cell 11 at j = 3965: u = 1187 + 3965*4096 = 16241827, B = 9355292434, arrivals 233/214. -/
theorem cell11_arrivals :
    iter 233 9355292434 = 1 ∧ iter 214 84197631905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9355292434 ↔ P 84197631905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9355292434 ≠ iter k 84197631905 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3965: u = 7331 + 3965*8192 = 32488611, B = 18713440018, arrivals 85/307. -/
theorem cell12_arrivals :
    iter 85 18713440018 = 1 ∧ iter 307 168420960161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18713440018 ↔ P 168420960161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 306, value 2. -/
theorem cell12_meet : iter 306 18713440018 = iter 306 168420960161 := by
  decide +kernel
/-- Cell 13 at j = 3965: u = 3235 + 3965*16384 = 64965795, B = 37420298002, arrivals 121/167. -/
theorem cell13_arrivals :
    iter 121 37420298002 = 1 ∧ iter 167 336782682017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37420298002 ↔ P 336782682017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 37420298002 = iter 166 336782682017 := by
  decide +kernel
/-- Cell 14 at j = 3965: u = 11427 + 3965*32768 = 129936547, B = 74843451154, arrivals 225/225. -/
theorem cell14_arrivals :
    iter 225 74843451154 = 1 ∧ iter 225 673591060385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74843451154 ↔ P 673591060385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 316459262. -/
theorem cell14_meet : iter 38 74843451154 = iter 38 673591060385 := by
  decide +kernel
/-- Cell 16 at j = 3965: u = 27811 + 3965*131072 = 519728291, B = 299363495698, arrivals 181/254. -/
theorem cell16_arrivals :
    iter 181 299363495698 = 1 ∧ iter 254 2694271461281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299363495698 ↔ P 2694271461281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 299363495698 ≠ iter k 2694271461281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3965: u = 224419 + 3965*262144 = 1039625379, B = 598824218386, arrivals 228/144. -/
theorem cell17_arrivals :
    iter 228 598824218386 = 1 ∧ iter 144 5389417965473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598824218386 ↔ P 5389417965473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 598824218386 = iter 227 5389417965473 := by
  decide +kernel
/-- Cell 18 at j = 3965: u = 93347 + 3965*524288 = 2078895267, B = 1197443673874, arrivals 248/129. -/
theorem cell18_arrivals :
    iter 248 1197443673874 = 1 ∧ iter 129 10776993064865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1197443673874 ↔ P 10776993064865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1197443673874 ≠ iter k 10776993064865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3965: u = 409824419 + 3965*452984832 = 1796494683299, B = 1034780937580306, arrivals 245/272. -/
theorem cell28_arrivals :
    iter 245 1034780937580306 = 1 ∧ iter 272 9313028438222753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034780937580306 ↔ P 9313028438222753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1034780937580306 ≠ iter k 9313028438222753 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3965: [0, 2, 3, 6, 8, 9, 11, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4567762 ≠ iter k 41109857 ∧
    iter k 18274834 ≠ iter k 164473505 ∧
    iter k 36547858 ≠ iter k 328930721 ∧
    iter k 292388626 ≠ iter k 2631497633 ∧
    iter k 1169567506 ≠ iter k 10526107553 ∧
    iter k 2339041042 ≠ iter k 21051369377 ∧
    iter k 9355292434 ≠ iter k 84197631905 ∧
    iter k 299363495698 ≠ iter k 2694271461281 ∧
    iter k 1197443673874 ≠ iter k 10776993064865 ∧
    iter k 1034780937580306 ≠ iter k 9313028438222753 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3965

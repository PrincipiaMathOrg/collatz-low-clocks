set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2710.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2710, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2710 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2710.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2710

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










/-- Cell 0 at j = 2710: u = 0 + 2710*2 = 5420, B = 3122002, arrivals 104/93. -/
theorem cell0_arrivals :
    iter 104 3122002 = 1 ∧ iter 93 28098017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3122002 ↔ P 28098017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3122002 ≠ iter k 28098017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2710: u = 1 + 2710*4 = 10841, B = 6244498, arrivals 91/91. -/
theorem cell1_arrivals :
    iter 91 6244498 = 1 ∧ iter 91 56200481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6244498 ↔ P 56200481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 47, value 4178. -/
theorem cell1_meet : iter 47 6244498 = iter 47 56200481 := by
  decide +kernel
/-- Cell 2 at j = 2710: u = 7 + 2710*8 = 21687, B = 12491794, arrivals 54/157. -/
theorem cell2_arrivals :
    iter 54 12491794 = 1 ∧ iter 157 112426145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12491794 ↔ P 112426145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12491794 ≠ iter k 112426145 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2710: u = 11 + 2710*16 = 43371, B = 24981778, arrivals 131/158. -/
theorem cell3_arrivals :
    iter 131 24981778 = 1 ∧ iter 158 224836001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24981778 ↔ P 224836001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24981778 ≠ iter k 224836001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2710: u = 19 + 2710*32 = 86739, B = 49961746, arrivals 94/216. -/
theorem cell4_arrivals :
    iter 94 49961746 = 1 ∧ iter 216 449655713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49961746 ↔ P 449655713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 215, value 2. -/
theorem cell4_meet : iter 215 49961746 = iter 215 449655713 := by
  decide +kernel
/-- Cell 5 at j = 2710: u = 3 + 2710*64 = 173443, B = 99903250, arrivals 95/198. -/
theorem cell5_arrivals :
    iter 95 99903250 = 1 ∧ iter 198 899129249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99903250 ↔ P 899129249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 99903250 ≠ iter k 899129249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2710: u = 99 + 2710*128 = 346979, B = 199859986, arrivals 96/110. -/
theorem cell6_arrivals :
    iter 96 199859986 = 1 ∧ iter 110 1798739873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199859986 ↔ P 1798739873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 109, value 2. -/
theorem cell6_meet : iter 109 199859986 = iter 109 1798739873 := by
  decide +kernel
/-- Cell 7 at j = 2710: u = 35 + 2710*256 = 693795, B = 399626002, arrivals 127/97. -/
theorem cell7_arrivals :
    iter 127 399626002 = 1 ∧ iter 97 3596634017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399626002 ↔ P 3596634017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 126, value 2. -/
theorem cell7_meet : iter 126 399626002 = iter 126 3596634017 := by
  decide +kernel
/-- Cell 8 at j = 2710: u = 419 + 2710*512 = 1387939, B = 799452946, arrivals 144/112. -/
theorem cell8_arrivals :
    iter 144 799452946 = 1 ∧ iter 112 7195076513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799452946 ↔ P 7195076513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 143, value 2. -/
theorem cell8_meet : iter 143 799452946 = iter 143 7195076513 := by
  decide +kernel
/-- Cell 9 at j = 2710: u = 675 + 2710*1024 = 2775715, B = 1598811922, arrivals 202/137. -/
theorem cell9_arrivals :
    iter 202 1598811922 = 1 ∧ iter 137 14389307297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1598811922 ↔ P 14389307297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1598811922 ≠ iter k 14389307297 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2710: u = 163 + 2710*2048 = 5550243, B = 3196940050, arrivals 157/241. -/
theorem cell10_arrivals :
    iter 157 3196940050 = 1 ∧ iter 241 28772460449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3196940050 ↔ P 28772460449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 240, value 2. -/
theorem cell10_meet : iter 240 3196940050 = iter 240 28772460449 := by
  decide +kernel
/-- Cell 11 at j = 2710: u = 1187 + 2710*4096 = 11101347, B = 6394375954, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 6394375954 = 1 ∧ iter 166 57549383585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6394375954 ↔ P 57549383585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 37978220. -/
theorem cell11_meet : iter 28 6394375954 = iter 28 57549383585 := by
  decide +kernel
/-- Cell 12 at j = 2710: u = 7331 + 2710*8192 = 22207651, B = 12791607058, arrivals 102/132. -/
theorem cell12_arrivals :
    iter 102 12791607058 = 1 ∧ iter 132 115124463521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12791607058 ↔ P 115124463521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 131, value 2. -/
theorem cell12_meet : iter 131 12791607058 = iter 131 115124463521 := by
  decide +kernel
/-- Cell 13 at j = 2710: u = 3235 + 2710*16384 = 44403875, B = 25576632082, arrivals 133/206. -/
theorem cell13_arrivals :
    iter 133 25576632082 = 1 ∧ iter 206 230189688737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25576632082 ↔ P 230189688737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25576632082 ≠ iter k 230189688737 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2710: u = 11427 + 2710*32768 = 88812707, B = 51156119314, arrivals 118/172. -/
theorem cell14_arrivals :
    iter 118 51156119314 = 1 ∧ iter 172 460405073825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51156119314 ↔ P 460405073825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 171, value 2. -/
theorem cell14_meet : iter 171 51156119314 = iter 171 460405073825 := by
  decide +kernel
/-- Cell 16 at j = 2710: u = 27811 + 2710*131072 = 355232931, B = 204614168338, arrivals 136/174. -/
theorem cell16_arrivals :
    iter 136 204614168338 = 1 ∧ iter 174 1841527515041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204614168338 ↔ P 1841527515041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 204614168338 = iter 173 1841527515041 := by
  decide +kernel
/-- Cell 17 at j = 2710: u = 224419 + 2710*262144 = 710634659, B = 409325563666, arrivals 175/121. -/
theorem cell17_arrivals :
    iter 175 409325563666 = 1 ∧ iter 121 3683930072993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409325563666 ↔ P 3683930072993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 174, value 2. -/
theorem cell17_meet : iter 174 409325563666 = iter 174 3683930072993 := by
  decide +kernel
/-- Cell 18 at j = 2710: u = 93347 + 2710*524288 = 1420913827, B = 818446364434, arrivals 154/111. -/
theorem cell18_arrivals :
    iter 154 818446364434 = 1 ∧ iter 111 7366017279905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818446364434 ↔ P 7366017279905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 818446364434 ≠ iter k 7366017279905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2710: u = 409824419 + 2710*452984832 = 1227998719139, B = 707327262224146, arrivals 281/178. -/
theorem cell28_arrivals :
    iter 281 707327262224146 = 1 ∧ iter 178 6365945360017313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707327262224146 ↔ P 6365945360017313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 707327262224146 ≠ iter k 6365945360017313 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2710: [0, 2, 3, 5, 9, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3122002 ≠ iter k 28098017 ∧
    iter k 12491794 ≠ iter k 112426145 ∧
    iter k 24981778 ≠ iter k 224836001 ∧
    iter k 99903250 ≠ iter k 899129249 ∧
    iter k 1598811922 ≠ iter k 14389307297 ∧
    iter k 25576632082 ≠ iter k 230189688737 ∧
    iter k 818446364434 ≠ iter k 7366017279905 ∧
    iter k 707327262224146 ≠ iter k 6365945360017313 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2710

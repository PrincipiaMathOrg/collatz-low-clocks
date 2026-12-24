import Collatz.Community.Ledger.ClockSevenSquare

/-!
Clock seven, profile (4,6).  Two local tripling comparisons transfer the
right arm to the input W/8 on an infinite collection of synchronized
lower branches.  All conclusions are equivalences for every label
invariant under the Collatz shortcut.  There is no assumption of global
convergence, no hidden rank, and no use of unproved project declarations.
Derived from the ClockSevenPair and ClockSevenSquare calculations
(Fabian Franz with Astra, ChatGPT).
-/

namespace CollatzConjecture.ClockSevenTwelve

def T (n : ℕ) := if n % 2 = 0 then n / 2 else (3*n+1)/2

def W (t : ℕ) := 6496 + 6561*t
def v (t : ℕ) := 12991 + 13122*t
def q (t : ℕ) := 23095 + 23328*t
def x (t : ℕ) := 4330 + 4374*t

set_option maxHeartbeats 1000000

private theorem edge {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    {x y : Nat} (h : T x = y) : P x ↔ P y := by
  rw [← h]
  exact step x

private theorem repeatBlock {P : Nat → Prop} {A B d : Nat} (ha : 0<A) (hb : 0<B)
    (block : ∀ x : Nat, 0<x → (P (A*x-d) ↔ P (B*x-d)))
    (m x : Nat) (hx : 0<x) : P (A^m*x-d) ↔ P (B^m*x-d) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (A^m) A,
        Nat.mul_assoc A, Nat.mul_assoc (B^m)]
    refine (block _ (Nat.mul_pos (Nat.pow_pos ha) hx)).trans ?_
    rw [← Nat.mul_assoc B, Nat.mul_comm B (A^m), Nat.mul_assoc]
    exact ih _ (Nat.mul_pos hb hx)

private theorem cycleQ {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    (x : Nat) (hx : 0<x) : P (8*x-5) ↔ P (9*x-5) := by
  calc
    _ ↔ P (12*x-7) := edge step (by unfold T; split <;> omega)
    _ ↔ P (18*x-10) := edge step (by unfold T; split <;> omega)
    _ ↔ P (9*x-5) := edge step (by unfold T; split <;> omega)

private theorem startQ {P : Nat → Prop} (step : ∀ n, P n ↔ P (T n))
    (x : Nat) (hx : 0<x) : P (432*x-28) ↔ P (81*x-5) := by
  calc
    _ ↔ P (216*x-14) := edge step (by unfold T; split <;> omega)
    _ ↔ P (108*x-7) := edge step (by unfold T; split <;> omega)
    _ ↔ P (162*x-10) := edge step (by unfold T; split <;> omega)
    _ ↔ P (81*x-5) := edge step (by unfold T; split <;> omega)


variable {P : ℕ → Prop}

/-- Exact tripling obligation at a single input. -/
def Gate (P : ℕ → Prop) (i : ℕ) := P i ↔ P (9*i-1)

private theorem cycleTen (step : ∀ i, P i ↔ P (T i)) (u : ℕ) (_hu : 0 < u) :
    P (8*u-10) ↔ P (9*u-10) := by
  calc
    _ ↔ P (4*u-5) := edge step (by unfold T; split <;> omega)
    _ ↔ P (6*u-7) := edge step (by unfold T; split <;> omega)
    _ ↔ _ := edge step (by unfold T; split <;> omega)

private theorem gateQ (step : ∀ i, P i ↔ P (T i)) {t : ℕ} (g : Gate P (q t)) :
    P (v t) ↔ P (54*W t-28) := by
  unfold Gate at g
  refine Iff.trans ?_ (g.trans ?_)
  · unfold v q
    calc
      _ ↔ P (19487+19683*t) := edge step (by unfold T; split <;> omega)
      _ ↔ P (38974+39366*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ P (77948+78732*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ P (51965+52488*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ P (34643+34992*t) := (edge step (by unfold T; split <;> omega)).symm
      _ ↔ _ := (edge step (by unfold T; split <;> omega)).symm
  · unfold q W
    calc
      _ ↔ P (103927+104976*t) := edge step (by unfold T; split <;> omega)
      _ ↔ P (155891+157464*t) := edge step (by unfold T; split <;> omega)
      _ ↔ P (233837+236196*t) := edge step (by unfold T; split <;> omega)
      _ ↔ _ := edge step (by unfold T; split <;> omega)

private theorem gateX (step : ∀ i, P i ↔ P (T i)) {t : ℕ} (g : Gate P (x t))
    (h8 : 8 ∣ W t) : P (W t/8) ↔ P (9*W t-10) := by
  have a : P (x t) ↔ P (W t/8) := by
    unfold W at h8
    unfold W x
    calc
      _ ↔ P (2165+2187*t) := edge step (by unfold T; split <;> omega)
      _ ↔ P ((6496+6561*t)/2) := edge step (by unfold T; split <;> omega)
      _ ↔ P ((6496+6561*t)/4) := edge step (by unfold T; split <;> omega)
      _ ↔ _ := edge step (by unfold T; split <;> omega)
  unfold Gate at g
  refine a.symm.trans (g.trans ?_)
  exact edge step (by unfold T W x; split <;> omega)

/-- The q comparison alone produces the middle label. -/
theorem middleExit (step : ∀ i, P i ↔ P (T i)) {t m w M : ℕ}
    (gm : 0 < m) (hw : 0 < w) (shape : W t = 8^m*w)
    (level : 9^(m+1)*w + 1 = 16*M) (gq : Gate P (q t)) :
    P (v t) ↔ P (3*M-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt gm)
  have hz : 0 < 8^j*w := Nat.mul_pos (Nat.pow_pos (by decide)) hw
  have ha := gateQ step gq
  rw [shape,Nat.pow_succ',Nat.mul_assoc,← Nat.mul_assoc 54 8] at ha
  have hb := startQ step (8^j*w) hz
  have hc := repeatBlock (by decide : 0<8) (by decide : 0<9)
    (cycleQ step) j (81*w) (by omega)
  rw [show 8^j*(81*w)=81*(8^j*w) by ring,
      show 9^j*(81*w)=9^(j.succ+1)*w by rw [Nat.pow_succ, Nat.pow_succ]; ring] at hc
  refine (ha.trans (hb.trans hc)).trans ?_
  calc
    _ ↔ P (8*M-3) := edge step (by unfold T; split <;> omega)
    _ ↔ P (12*M-4) := edge step (by unfold T; split <;> omega)
    _ ↔ P (6*M-2) := edge step (by unfold T; split <;> omega)
    _ ↔ _ := edge step (by unfold T; split <;> omega)

/-- The x comparison gives the lower outside label when M is even. -/
theorem lowerExit (step : ∀ i, P i ↔ P (T i)) {t m w M : ℕ}
    (gm : 0 < m) (hw : 0 < w) (shape : W t = 8^m*w)
    (level : 9^(m+1)*w + 1 = 16*M) (gx : Gate P (x t)) (evenM : 2 ∣ M) :
    P (W t/8) ↔ P (M-1) := by
  have e : 8 ∣ W t := by
    rw [shape]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 8 (show 1 ≤ m by omega)) _
  have ha := gateX step gx e
  have hc := repeatBlock (by decide : 0<8) (by decide : 0<9)
    (cycleTen step) m (9*w) (by omega)
  rw [show 8^m*(9*w)=9*W t by rw [shape]; ring,
      show 9^m*(9*w)=9^(m+1)*w by rw [Nat.pow_succ]; ring] at hc
  refine (ha.trans hc).trans ?_
  calc
    _ ↔ P (24*M-16) := edge step (by unfold T; split <;> omega)
    _ ↔ P (12*M-8) := edge step (by unfold T; split <;> omega)
    _ ↔ P (6*M-4) := edge step (by unfold T; split <;> omega)
    _ ↔ P (3*M-2) := edge step (by unfold T; split <;> omega)
    _ ↔ P ((3*M-2)/2) := edge step (by unfold T; split <;> omega)
    _ ↔ _ := (edge step (by unfold T; split <;> omega)).symm

/-- After a common odd run, residue 3 mod 4 selects the lower pair. -/
theorem lowerMeet (step : ∀ i, P i ↔ P (T i)) {k z : ℕ}
    (hy : (3^k*z)%4=3) : P (2^k*z-1) ↔ P (3*(2^k*z)-1) := by
  have hz : 0 < z := by
    by_contra h
    rw [show z=0 by omega, Nat.mul_zero] at hy
    omega
  have oddRun : ∀ u : ℕ, 0 < u → (P (2^k*u-1) ↔ P (3^k*u-1)) := by
    intro u hu
    refine repeatBlock (by decide : 0<2) (by decide : 0<3) ?_ k u hu
    intro s hs
    exact edge step (by unfold T; split <;> omega)
  rw [show 3*(2^k*z)=2^k*(3*z) by ring, oddRun z hz, oddRun (3*z) (by omega),
    show 3^k*(3*z)=3*(3^k*z) by ring]
  let r := (3^k*z)/4
  have eq : 3^k*z=4*r+3 := by unfold r; omega
  rw [eq]
  calc
    _ ↔ P (2*r+1) := edge step (by unfold T; split <;> omega)
    _ ↔ P (3*r+2) := edge step (by unfold T; split <;> omega)
    _ ↔ P (6*r+4) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ _ := (edge step (by unfold T; split <;> omega)).symm

/-- Exact choice between the two neighboring multiples of 12. -/
theorem twelveChoice (step : ∀ i, P i ↔ P (T i)) {t m w M k z d : ℕ}
    (gm : 0 < m) (hw : 0 < w) (shape : W t = 8^m*w)
    (level : 9^(m+1)*w + 1 = 16*M) (gq : Gate P (q t))
    (hd : 12*d+4=16*M) (run : M=2^k*z) (odd : z%2=1) :
    if (3^k*z)%4=3 then (P (v t) ↔ P (3*(d-1)))
    else (P (v t) ↔ P (3*d)) := by
  have middle := middleExit step gm hw shape level gq
  split
  · rename_i h
    have link := lowerMeet step h
    rw [← run] at link
    refine (middle.trans link.symm).trans ?_
    symm
    calc
      _ ↔ P (2*M-2) := edge step (by unfold T; split <;> omega)
      _ ↔ _ := edge step (by unfold T; split <;> omega)
  · rename_i h
    have par : (3^k*z)%2=1 := by rw [Nat.mul_mod,odd,Nat.pow_mod]; simp
    have h3 : (3^k*(3*z))%4=3 := by rw [show 3^k*(3*z)=3*(3^k*z) by ring]; omega
    have link := lowerMeet step h3
    rw [show 2^k*(3*z)=3*M by rw [run]; ring, ← Nat.mul_assoc 3 3] at link
    refine (middle.trans link).trans ?_
    symm
    calc
      _ ↔ P (6*M-1) := edge step (by unfold T; split <;> omega)
      _ ↔ _ := edge step (by unfold T; split <;> omega)

/-- Every lower choice with k positive transfers to W/8. -/
theorem lowerFamily (step : ∀ i, P i ↔ P (T i)) {t m w M k z : ℕ}
    (gm : 0 < m) (hw : 0 < w) (shape : W t = 8^m*w)
    (level : 9^(m+1)*w + 1 = 16*M)
    (gq : Gate P (q t)) (gx : Gate P (x t))
    (run : M=2^k*z) (hk : 0 < k) (hy : (3^k*z)%4=3) :
    P (v t) ↔ P (W t/8) := by
  have evenM : 2 ∣ M := by
    rw [run]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 1 ≤ k by omega)) _
  have link := lowerMeet step hy
  rw [← run] at link
  exact (middleExit step gm hw shape level gq).trans
    (link.symm.trans (lowerExit step gm hw shape level gx evenM).symm)

/-- Only the original two gate agreements and one interval label are needed.
The named parent and both gate inputs are explicit. -/
theorem lowerPaid (step : ∀ i, P i ↔ P (T i)) {t m w M k z : ℕ}
    (gm : 0 < m) (hw : 0 < w) (shape : W t = 8^m*w)
    (level : 9^(m+1)*w + 1 = 16*M)
    (gq : Gate P (q t)) (gx : Gate P (x t))
    (run : M=2^k*z) (hk : 0 < k) (hy : (3^k*z)%4=3)
    (interval : ∀ a : ℕ, 0<a → 38*a < 36496+36864*t → P a) :
    P (v t) := by
  apply (lowerFamily step gm hw shape level gq gx run hk hy).mpr
  apply interval <;> unfold W <;> omega


/- This fragment goes inside namespace CollatzConjecture.ClockSevenTwelve. -/

private theorem runMult (step : ∀ i, P i ↔ P (T i)) {k z : ℕ} (hz : 0 < z)
    (b : ℕ) (hb : 0 < b) : P (b*(2^k*z)-1) ↔ P (b*(3^k*z)-1) := by
  rw [show b*(2^k*z)=2^k*(b*z) by ring, show b*(3^k*z)=3^k*(b*z) by ring]
  refine repeatBlock (by decide : 0<2) (by decide : 0<3) ?_ k (b*z) (Nat.mul_pos hb hz)
  intro s hs
  exact edge step (by unfold T; split <;> omega)

private theorem paidArm (step : ∀ i, P i ↔ P (T i)) {m w M : ℕ}
    (hw : 0 < w) (level : 9^(m+1)*w + 1 = 16*M) :
    P (4^(m+1)*w-1) ↔ P (27*M-1) := by
  have link : P (4^(m+1)*w-1) ↔ P (9^(m+1)*w-1) := by
    refine repeatBlock (by decide : 0<4) (by decide : 0<9) ?_ (m+1) w hw
    intro s hs
    calc
      _ ↔ P (6*s-1) := edge step (by unfold T; split <;> omega)
      _ ↔ _ := edge step (by unfold T; split <;> omega)
  refine link.trans ?_
  calc
    _ ↔ P (8*M-1) := edge step (by unfold T; split <;> omega)
    _ ↔ P (12*M-1) := edge step (by unfold T; split <;> omega)
    _ ↔ P (18*M-1) := edge step (by unfold T; split <;> omega)
    _ ↔ _ := edge step (by unfold T; split <;> omega)

def reduced (y : ℕ) := if y%4=1 then (9*y-1)/4 else (3*y-1)/4

private theorem toReduced (step : ∀ i, P i ↔ P (T i)) {y : ℕ} (odd : y%2=1) :
    (P (3*y-1) ↔ P (reduced y)) ∧ (P (27*y-1) ↔ P (9*reduced y+2)) := by
  unfold reduced
  split
  · constructor
    · calc
        _ ↔ P ((3*y-1)/2) := edge step (by unfold T; split <;> omega)
        _ ↔ _ := edge step (by unfold T; split <;> omega)
    · calc
        _ ↔ P ((27*y-1)/2) := edge step (by unfold T; split <;> omega)
        _ ↔ _ := edge step (by unfold T; split <;> omega)
  · constructor
    · calc
        _ ↔ P ((3*y-1)/2) := edge step (by unfold T; split <;> omega)
        _ ↔ _ := edge step (by unfold T; split <;> omega)
    · calc
        _ ↔ P ((27*y-1)/2) := edge step (by unfold T; split <;> omega)
        _ ↔ _ := edge step (by unfold T; split <;> omega)

/-- The remaining pair is the Hart pair (r,9r+2) with the second label
reachable from a small input. Only the q gate is used. -/
theorem hartPair (step : ∀ i, P i ↔ P (T i)) {t m w M k z : ℕ}
    (gm : 0 < m) (hw : 0 < w) (shape : W t = 8^m*w)
    (level : 9^(m+1)*w + 1 = 16*M) (gq : Gate P (q t))
    (run : M=2^k*z) (odd : z%2=1) :
    (P (v t) ↔ P (reduced (3^k*z))) ∧
    (P (4^(m+1)*w-1) ↔ P (9*reduced (3^k*z)+2)) := by
  have l := middleExit step gm hw shape level gq
  have h := paidArm step hw level
  rw [run] at l h
  have odd' : (3^k*z)%2=1 := by rw [Nat.mul_mod,odd,Nat.pow_mod]; simp
  obtain ⟨u,b⟩ := toReduced step odd'
  exact ⟨l.trans ((runMult (k:=k) (z:=z) step (by omega) 3 (by decide)).trans u),
    h.trans ((runMult (k:=k) (z:=z) step (by omega) 27 (by decide)).trans b)⟩

private theorem meet46 (step : ∀ i, P i ↔ P (T i)) {r : ℕ} (h : r%64=46) :
    P r ↔ P (9*r+2) := by
  let j := r/64
  have eq : r=46+64*j := by unfold j; omega
  rw [eq]
  calc
    _ ↔ P (23+32*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (35+48*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (53+72*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (80+108*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (40+54*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (20+27*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (13+18*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (26+36*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (52+72*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (104+144*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (208+288*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ _ := (edge step (by unfold T; split <;> omega)).symm

private theorem meet30 (step : ∀ i, P i ↔ P (T i)) {r : ℕ} (h : r%128=30) :
    P r ↔ P (9*r+2) := by
  let j := r/128
  have eq : r=30+128*j := by unfold j; omega
  rw [eq]
  calc
    _ ↔ P (15+64*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (23+96*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (35+144*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (53+216*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (80+324*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (40+162*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (20+81*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (13+54*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (26+108*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (17+72*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (34+144*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (68+288*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (136+576*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ _ := (edge step (by unfold T; split <;> omega)).symm

private theorem meet59 (step : ∀ i, P i ↔ P (T i)) {r : ℕ} (h : r%128=59) :
    P r ↔ P (9*r+2) := by
  let j := r/128
  have eq : r=59+128*j := by unfold j; omega
  rw [eq]
  calc
    _ ↔ P (89+192*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (134+288*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (67+144*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (101+216*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (152+324*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (76+162*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (38+81*j) := edge step (by unfold T; split <;> omega)
    _ ↔ P (25+54*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (50+108*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (100+216*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (200+432*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (400+864*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ P (800+1728*j) := (edge step (by unfold T; split <;> omega)).symm
    _ ↔ _ := (edge step (by unfold T; split <;> omega)).symm


/-- Four residue classes modulo 128, including two new seven-step mergers.
The corresponding odd y modulo 512 are 49,79,147,197,211,241,305,403. -/
theorem extraFamily (step : ∀ i, P i ↔ P (T i)) {t m w M k z : ℕ}
    (gm : 0 < m) (hw : 0 < w) (shape : W t = 8^m*w)
    (level : 9^(m+1)*w + 1 = 16*M) (gq : Gate P (q t))
    (run : M=2^k*z) (odd : z%2=1)
    (res : reduced (3^k*z)%64=46 ∨ reduced (3^k*z)%128=30 ∨ reduced (3^k*z)%128=59) :
    P (v t) ↔ P (4^(m+1)*w-1) := by
  obtain ⟨l,h⟩ := hartPair step gm hw shape level gq run odd
  refine l.trans (Iff.trans ?_ h.symm)
  rcases res with a|a|a
  · exact meet46 step a
  · exact meet30 step a
  · exact meet59 step a

/-- At every m ≥ 5 the extra return is inside the 38-interval. -/
theorem extraPaid (step : ∀ i, P i ↔ P (T i)) {t m w M k z : ℕ}
    (gm : 5 ≤ m) (hw : 0 < w) (shape : W t = 8^m*w)
    (level : 9^(m+1)*w + 1 = 16*M) (gq : Gate P (q t))
    (run : M=2^k*z) (odd : z%2=1)
    (res : reduced (3^k*z)%64=46 ∨ reduced (3^k*z)%128=30 ∨ reduced (3^k*z)%128=59)
    (interval : ∀ a : ℕ, 0<a → 38*a < 36496+36864*t → P a) :
    P (v t) := by
  apply (extraFamily step (by omega) hw shape level gq run odd res).mpr
  have bound : 8*(4^(m+1)*w) ≤ 8^m*w := by
    have H := Nat.mul_le_mul_right w
      (Nat.pow_le_pow_right (by decide : 0<2) (show 3+2*(m+1) ≤ 3*m by omega))
    rw [Nat.pow_add, Nat.pow_mul 2 2, Nat.pow_mul 2 3, Nat.mul_assoc] at H
    exact H
  have pos : 4 ≤ 4^(m+1)*w :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<4) (show 1 ≤ m+1 by omega))
      (by simpa using Nat.mul_le_mul_left (4^(m+1)) hw)
  unfold W at shape
  apply interval <;> omega

end CollatzConjecture.ClockSevenTwelve

namespace CollatzConjecture.ClockSevenTwelve
open TriplingClockSevenPair (R6 b u)
open SquareTriplingDepthSevenPriceBank
open private extendedTriplingWeight_compatible from Collatz.Ledger.TriplingRevisedRank
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

private theorem nextStep (a : ℕ) : ReachesOne a ↔ ReachesOne (shortcutStep a) := by
  rw [reachesOne_iff_shortcut a, reachesOne_iff_shortcut (shortcutStep a)]
  exact (shortcutReachesOne_step_iff a).symm

private theorem stepT (a : ℕ) : ReachesOne a ↔ ReachesOne (T a) := by
  simpa only [T,shortcutStep,Nat.even_iff] using nextStep a

private theorem floorR (a : ℕ) : a ≤ R6 a :=
  (extendedTriplingWeight_ge a).trans (bounds extendedTriplingWeight_compatible a).1

theorem secondMargin {t : ℕ} (ht : 16 ∣ t) :
    R6 (x t) = x t ∧ 32166 + 32490*t ≤ R6 (b t) - R6 (x t) := by
  obtain ⟨j,rfl⟩ := ht
  have fee := prices extendedTriplingWeight_compatible (4330,69984) j (by decide +kernel)
  rw [show rule.fee (4330,69984) = 1 by decide +kernel,Nat.one_mul] at fee
  change R6 (4330+69984*j) ≤ 4330+69984*j at fee
  have ag : R6 (x (16*j))=x (16*j) := by
    rw [show x (16*j)=4330+69984*j by unfold x; omega]
    exact Nat.le_antisymm fee (floorR _)
  have low := floorR (b (16*j))
  refine ⟨ag,?_⟩
  rw [ag]
  unfold b at low
  unfold b x
  omega

/-- Two further returns, with the original rank hypothesis as sole induction input. -/
theorem twelveComparison {t m w M k z : ℕ}
    (gm : 5 ≤ m) (hw : 0 < w) (shape : W t = 8^m*w)
    (level : 9^(m+1)*w + 1 = 16*M)
    (run : M=2^k*z) (odd : z%2=1)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (ok : (0<k ∧ (3^k*z)%4=3) ∨
       reduced (3^k*z)%64=46 ∨ reduced (3^k*z)%128=30 ∨ reduced (3^k*z)%128=59) :
    ReachesOne (u t) ↔ ReachesOne (v t) := by
  have h := TriplingClockSevenPair.profile t
  have left : ReachesOne (u t) := by
    have ag := below
    rw [h.1] at ag
    exact (TriplingClockSevenLeft.all_left nextStep extendedTriplingWeight_compatible
      (d := 4) (D := 6) (v := TriplingClockSevenPair.v t) (by decide) (Or.inl rfl)
      (by unfold u; omega) h.2.2.2.2.1
      (by rw [show (3:ℕ)^6 = 729 by decide, Nat.add_comm 1]; exact h.2.1) ag).mpr ⟨0,rfl⟩
  have small : ∀ a : ℕ, 0<a → 38*a < 36496+36864*t → ReachesOne a := by
    intro a ha cheap
    exact (initial_interval nextStep (prices extendedTriplingWeight_compatible) below
      ha (Nat.lt_of_lt_of_le cheap (floorR (b t)))).mpr ⟨0,rfl⟩
  have gq : Gate ReachesOne (q t) := by
    have gap := (TriplingClockSevenPair.budgets t).2.2.1
    change 13401+13536*t ≤ R6 (b t)-R6 (q t) at gap
    exact below (q t) (by unfold q; omega) (by unfold q; omega) (by omega)
  refine ⟨fun _ => ?_,fun _ => left⟩
  rcases ok with ⟨hk,hy⟩|res
  · have D : 8^2 ∣ 8^m*w := dvd_mul_of_dvd_left (pow_dvd_pow 8 (by omega : 2 ≤ m)) _
    have dt : 16 ∣ t := by unfold W at shape; omega
    have gap := (secondMargin dt).2
    have gx : Gate ReachesOne (x t) :=
      below (x t) (by unfold x; omega) (by unfold x; omega) (by omega)
    exact lowerPaid stepT (by omega) hw shape level gq gx run hk hy small
  · exact extraPaid stepT gm hw shape level gq run odd res small


/-- Two explicit residue classes of N, valid at every m ≥ 5.
For m = 11*n with n even these lie inside the exceptional w = 7 mod 16. -/
theorem twoLowerClasses {t m w : ℕ}
    (gm : 5 ≤ m) (hw : 0 < w) (shape : W t = 8^m*w)
    (below : TriplingAgreementBelowWith R6 ReachesOne (b t))
    (ok : (9^(m+1)*w)%128=31 ∨ (9^(m+1)*w)%256=191) :
    ReachesOne (u t) ↔ ReachesOne (v t) := by
  let M := (9^(m+1)*w + 1)/16
  have level : 9^(m+1)*w + 1 = 16*M := by unfold M; omega
  rcases ok with a|a
  · exact twelveComparison (k:=1) (z:=M/2) gm hw shape level
      (by omega) (by omega) below (Or.inl ⟨by decide,by omega⟩)
  · exact twelveComparison (k:=2) (z:=M/4) gm hw shape level
      (by omega) (by omega) below (Or.inl ⟨by decide,by omega⟩)
end CollatzConjecture.ClockSevenTwelve

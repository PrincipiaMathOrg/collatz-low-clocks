import Collatz.Ledger.Row314PositiveFloor

namespace CollatzConjecture.Row314DyadicAnchor
open Row314PositiveFloor (Ticket Pool cheap line)
open Row314CriticalOriginal (old L original_buyer)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Ray40IntervalGeometry (buyer terminal)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 95000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {M : ℕ}

def node (k : ℕ) : Form := ⟨2^k-1,2^k⟩

theorem contact (inv : Inv P) (x y : Form) (i j n : ℕ)
    (left : 2^i ∣ x.slope) (right : 2^j ∣ y.slope) (same : endpoint x i=endpoint y j) :
    P (value x n) ↔ P (value y n) := by
  have a := line inv i (value x n)
  have b := line inv j (value y n)
  rw [endpoint_value x i n left,same] at a
  rw [endpoint_value y j n right] at b
  exact a.trans b.symm

theorem align (inv : Inv P) (f x y : Form) (i j u v n : ℕ)
    (test : 0 < f.constant ∧ 2^i ∣ f.slope ∧ 2^j ∣ (upper f).slope ∧
      2^u ∣ x.slope ∧ 2^v ∣ y.slope ∧ endpoint f i=endpoint x u ∧
      endpoint (upper f) j=endpoint y v) (ok : Q P (value f n)) :
    P (value x n) ↔ P (value y n) := by
  obtain ⟨p,a,b,c,d,e,h⟩ := test
  have lo := contact inv f x i u n a c e
  have hi := contact inv (upper f) y j v n b d h
  rw [upper_value f n p] at hi
  exact lo.symm.trans (Iff.trans ok hi)

def ten : Form := ⟨2785365088392105599604705586,2785365088392105618523029504⟩

theorem ticket_ten (n : ℕ) : Ticket (value ten n) := by
  change Ticket (2785365088392105599604705586+2785365088392105618523029504*n)
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,
    Row314JointInterior.b13824_12978[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (2785365088392105599604705586+2785365088392105618523029504*n)%309237645312=908794612018%309237645312
  omega

theorem ten_link (inv : Inv P) (pool : Pool P M) (z : ℕ) (hp : 0 < z)
    (fit : L*(36864*(2^46*z)) ≤ M) :
    P (2^36*z-1) ↔ P (2^46*z-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have ok : Q P (value ten n) :=
    cheap pool (ticket_ten n) (by unfold value ten; norm_num <;> omega) fit
  have g := align inv ten (node 36) (node 46) 88 88 36 46 n
    (by decide +kernel) ok
  rw [show value (node 36) n=2^36*(n+1)-1 by unfold value node;norm_num <;> omega,
      show value (node 46) n=2^46*(n+1)-1 by unfold value node;norm_num <;> omega] at g
  exact g


variable {w x h : ℕ}

/-- A short contact on the negative fixed point, iterated with
exactly the same budget. -/
theorem descend (inv : Inv P) (pool : Pool P M) (wp : 0 < w)
    (fit : L*(36864*(2^(36+10*h)*w)) ≤ M) :
    P (2^(36+10*h)*w-1) ↔ P (2^36*w-1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have cash : L*(36864*(2^(36+10*h)*w)) ≤ M := by
      refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 36+10*h ≤ 36+10*h.succ by omega))))) fit
    have next : L*(36864*(2^46*(2^(10*h)*w))) ≤ M := by
      rw [← Nat.mul_assoc (2^46),← pow_add,show 46+10*h=36+10*h.succ by omega]
      exact fit
    have e := ten_link inv pool (2^(10*h)*w) (by positivity) next
    rw [← Nat.mul_assoc (2^36),← Nat.mul_assoc (2^46),← pow_add,← pow_add,
      show 46+10*h=36+10*h.succ by omega] at e
    exact e.symm.trans (ih cash)

theorem small (inv : Inv P) (pool : Pool P M) (xp : 0 < x) (fit : 2^2131*x ≤ M) :
    P x ↔ P 1 := by
  have room : Row314SharperInterval.A*(196609*x) ≤ M := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ Row314SharperInterval.arithmetic.2.2.2).trans fit
  exact Row314SharperInterval.interval Row314SharperInterval.old inv room pool x xp le_rfl

theorem neg (inv : Inv P) (pool : Pool P M) (wp : 0 < w)
    (fit : L*(36864*(2^1836*w)) ≤ M) : P (2^1836*w-1) ↔ P 1 := by
  apply (descend (h:=180) inv pool wp fit).trans
  apply small inv pool (by norm_num <;> omega)
  refine (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans ?_
  rw [← Nat.mul_assoc]
  have e : 2^2131*2^36 ≤ L*(36864*2^1836) := by decide +kernel
  exact (Nat.mul_le_mul_right w e).trans (by simpa only [Nat.mul_assoc] using fit)

/-- The positive fixed phase has the same endpoint after two steps.
Its ternary offset is already covered by PositiveFloor. -/
theorem pos (inv : Inv P) (pool : Pool P M) (wp : 0 < w)
    (fit : L*(2^1880*w) ≤ M) : P (1+2^1880*w) ↔ P 1 := by
  have h := line inv (2*940) (1+4^940*w)
  rw [(Ray40IntervalGeometry.terminal_arms (by decide : 0 < 940) w).1] at h
  have cash : (L*2^1880)*w ≤ M := by rw [Nat.mul_assoc];exact fit
  have room : L*(3^940*w) ≤ M := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right w (by decide +kernel : L*3^940 ≤ L*2^1880)).trans cash
  -- The fixed positive branch needs only this numerical bound.
  have bottom : 2^2131*(2+3^65*w) ≤ M := by
    have t : 2+3^65*w ≤ (2+3^65)*w := by rw [Nat.add_mul]; omega
    have low := Nat.mul_le_mul_left (2^2131) t
    rw [← Nat.mul_assoc] at low
    exact low.trans ((Nat.mul_le_mul_right w
      (by decide +kernel : 2^2131*(2+3^65) ≤ L*2^1880)).trans cash)
  exact h.trans (Row314PositiveFloor.anchored inv pool wp (by decide : 65 ≤ 940) room bottom).1

theorem negative (inv : Inv P) (pool : Pool P M) (xp : 0 < x) (dv : 2^1836 ∣ x)
    (fit : L*(36864*x) ≤ M) : P (x-1) ↔ P 1 := by
  obtain ⟨w,rfl⟩ := dv
  exact neg (w:=w) inv pool (Nat.pos_of_ne_zero (by intro wz;rw [wz,Nat.mul_zero] at xp;omega)) fit

theorem positive (inv : Inv P) (pool : Pool P M) (xp : 0 < x) (dv : 2^1880 ∣ x)
    (fit : L*x ≤ M) : P (1+x) ↔ P 1 := by
  obtain ⟨w,rfl⟩ := dv
  exact pos (w:=w) inv pool (Nat.pos_of_ne_zero (by intro wz;rw [wz,Nat.mul_zero] at xp;omega)) fit

#print axioms contact
#print axioms align
#print axioms ten_link
#print axioms descend
#print axioms small
#print axioms neg
#print axioms pos
#print axioms negative
#print axioms positive
end CollatzConjecture.Row314DyadicAnchor

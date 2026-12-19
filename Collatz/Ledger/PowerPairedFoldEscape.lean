import Collatz.Ledger.PowerPairedClockGain

/-!
# A second genuine failed trit, including the possible circular fold

The four-step mate uses the low label of a failed trit and the actual
failure on its upper arm. It does not assume m is the first omission.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)

set_option maxHeartbeats 1700000
set_option maxRecDepth 11000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


open PowerPairedGaps (Price Affordable Arrives Common)
open PowerCofactorJoins (C right second_iff)
open PowerTradedPrice (factor)
open PowerPairedControls (Fwd)

variable {p n c : ℕ}


theorem mate_clocks (r : ℕ) :
    shortcutStep^[4] (16*r+1)=9*r+1 ∧
    shortcutStep^[4] (3*(16*r+1))=27*r+2 := by
  have f : Fwd 1 1 1 4 2:=PowerPairedControls.forward (by decide) (by decide +kernel)
  have g : Fwd 1 3 2 4 2:=PowerPairedControls.forward (by decide) (by decide +kernel)
  have a₀:=f (16*r+1) r (by omega)
  have b₀:=g (3*(16*r+1)) (3*r) (by omega)
  rw [one_mul] at a₀ b₀
  constructor <;> omega

theorem mate_labels (i₀ : Inv P) (r : ℕ) (o : 3*r%2=1) :
    (P (16*r+1) ↔ P (3*r)) ∧ (P (3*(16*r+1)) ↔ P (6*(3*r)+1)) := by
  obtain ⟨b₀,g⟩:=mate_clocks r
  constructor
  · rw [iterate i₀ 4,b₀, PowerRayTernary.oddStep i₀ o,show 1+3*(3*r)=9*r+1 by omega]
  rw [iterate i₀ 4,g,i₀ (6*(3*r)+1),nine,show 9*(3*r)+2=27*r+2 by omega]

theorem Restart.equiv (f : Restart s a v) (o : a%2=1) (i₀ : Inv P) :
    P (6*a+1) ↔ P (6*v+1) := by
  obtain ⟨k,z,j⟩:=f.invoice o
  have b₀ : Exit (3*a+1) := ⟨k+1,toll v,z,by rw [pow_succ',mul_assoc,← j];omega⟩
  have h₀:=b₀.free i₀
  rw [show 2*(3*a+1)-1=6*a+1 by omega,Nat.add_sub_cancel] at h₀
  obtain ⟨h,c₀⟩:=f.common
  exact h₀.trans ((iterate i₀ h _).trans (by rw [c₀]))

theorem Restart.mate (f : Restart s a v) (g : Break s a) (e : a=3*r) :
    a<16*r+1 ∧ Break s (16*r+1) ∧ Common (3*(16*r+1)) (6*v+1) := by
  subst a
  have o:=g.odd
  have p:=(mate_labels (P:=s.P) inv r o).1.mpr g.low
  have w : Common (3*(16*r+1)) (6*v+1) :=
    PowerPairedGaps.common_of_labels fun _ i₀ =>
      (mate_labels i₀ r o).2.trans (f.equiv o i₀)
  exact ⟨by omega,⟨by omega,p,fun y₀ => f.loss.high ((w.labels inv).mp y₀)⟩,w⟩

theorem large_power (b₀ : 8≤k) : 2^(k+6)<3^(k+1) := by
  induction k,b₀ using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [show k+1+6=k+6+1 by omega,pow_succ 2,pow_succ 3 (k+1)]
    omega

theorem avoid_four (o : 0<z) (h₀ : 3*a+1=2^(k+1)*z) (e : 4*v+1=3^k*z) :
    v≠a ∧ v≠2*a ∧ v≠4*a ∧ v≠8*a := by
  by_cases b₀ : 8≤k
  · have q₀:=Nat.mul_lt_mul_of_pos_right (large_power b₀) o
    rw [show k+6=5+(k+1) by omega,pow_add,mul_assoc,← h₀,pow_succ' 3 k,
      mul_assoc,← e] at q₀
    norm_num at q₀
    omega
  have c₀ : k≤7:=by omega
  interval_cases k <;> norm_num at h₀ e <;> omega

theorem Restart.avoid (f : Restart s a v) (g : Break s a) :
    v≠a ∧ v≠2*a ∧ v≠4*a ∧ v≠8*a := by
  obtain ⟨_,j,b₀⟩:=f.invoice g.odd
  exact avoid_four (toll_pos v) j b₀

theorem Restart.not_lift (f : Restart s a v) (m₀ : Missing s.P r) : a≠4*r+1 := by
  intro e
  have q₀:=f.value
  rw [e,charge_four m₀.odd] at q₀
  have b₀:=missing_mode m₀
  omega

#print axioms mate_clocks
#print axioms mate_labels
#print axioms Restart.equiv
#print axioms Restart.mate
#print axioms large_power
#print axioms avoid_four
#print axioms Restart.avoid
#print axioms Restart.not_lift
end CollatzConjecture.PowerPairedPropagation

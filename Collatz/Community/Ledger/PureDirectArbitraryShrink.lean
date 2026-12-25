import Collatz.Community.Ledger.DirectSimultaneousPackets
import Collatz.Community.Ledger.PureTernaryPhaseLift

namespace CollatzConjecture.PureDirectArbitraryShrink
open Function TriplingNineStackedThree
open DirectSimultaneousPackets PureTernaryPhaseLift

def parent (t : ℕ) : ℕ := 2^(812+66*t)-12

private theorem parent_price (t : ℕ) :
    EvenCoverActualParent.W (parent t)=81000*parent t := by
  have h : MixedBundleHeight.parent t 0=parent t := by
    have aeq : MixedBundleTrajectory.a (MixedBundleHeight.grade t)=812+66*t := by
      change 11*(73+6*t)+9=812+66*t
      ring
    change (2^(MixedBundleTrajectory.a (MixedBundleHeight.grade t))*(1+9*0)-12)=parent t
    rw [aeq] <;> simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] <;> rfl
  have row := MixedBundleHeight.row t 0
  rw [h] at row
  obtain ⟨i,hi⟩ : ∃ i, parent t=HeightThreeNormalForm.source i :=
    ⟨parent t/576,by change parent t=244+576*(parent t/576);omega⟩
  rw [hi,HeightThreeNormalForm.price]

private theorem pow_bound (a : ℕ) : a+1≤(2:ℕ)^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ];omega

private theorem locate {O b t : ℕ} (hb : b+12≤t)
    (hphase : (2:ℕ)^(812+66*t) ≡ b+12 [MOD 3^(O+2)]) :
    ∃ q, parent t=output O b q := by
  let A := (2:ℕ)^(812+66*t)
  let M := (3:ℕ)^(O+2)
  let X := b+12
  have hAX : X≤A := by
    have h := pow_bound (812+66*t)
    dsimp [X,A]
    omega
  have hdiv : X/M≤A/M := Nat.div_le_div_right hAX
  have hmod : A%M=X%M := hphase
  let q := A/M-X/M
  have hqs : A/M=X/M+q := by dsimp [q];omega
  have he : A=X+M*q := calc
    _ = A%M+M*(A/M) := (Nat.mod_add_div _ _).symm
    _ = X%M+M*(X/M+q) := by rw [hmod,hqs]
    _ = (X%M+M*(X/M))+M*q := by ring
    _ = _ := by rw [Nat.mod_add_div]
  have hM : M=9*3^O := by dsimp [M];rw [pow_add];ring
  rw [hM] at he
  refine ⟨q,?_⟩
  change A-12=b+9*3^O*q
  dsimp [X] at he
  omega

/-- At every prescribed depth j, an infinite pure-grade progression
admits one exact-W1 row303 donor at clock 58+29j. -/
theorem pure_progression (j : ℕ) :
    ∃ r : ℕ, ∀ v : ℕ, ∃ C : ℕ,
      let t := r+3^(39+19*j)*v
      let B := parent t
      0<C ∧ 2^(3+j)*C<B ∧ C%9=1 ∧
      EvenCoverActualParent.W C=81000*C ∧
      EvenCoverActualParent.W C<EvenCoverActualParent.W B ∧
      shortcutStep^[58+29*j] C=B ∧
      shortcutStep^[58+29*j] (9*C-1)=9*B-1 := by
  obtain ⟨c,b,p,hb⟩ := arbitrary j
  let O := 39+19*j
  have hx : (b+12)%9=4 := by omega
  obtain ⟨t,ht,hphase⟩ := phase_exists O (b+12) hx
  refine ⟨t+3^O*(b+12),?_⟩
  intro v
  let g := t+3^O*(b+12+v)
  have hg : g=t+3^O*(b+12)+3^O*v := by dsimp [g];ring
  have hs : b+12≤g := by
    have hpow : 1≤(3:ℕ)^O := by
      have hp : 0<(3:ℕ)^O := by positivity
      omega
    have hm := Nat.mul_le_mul_right (b+12+v) hpow
    dsimp [g]
    omega
  have hph := phase_progression O (b+12) t hphase (b+12+v)
  obtain ⟨q,hq⟩ := locate hs hph
  let C := input (58+29*j) c q
  have hd := p.donor q
  have hsh := p.shrink q
  have hct := p.contacts q
  have hpr := parent_price g
  have hsmall : 2^(3+j)*C<parent g := hq.symm ▸ hsh
  have hfee : EvenCoverActualParent.W C=81000*C := hd.2.2
  have hcost : EvenCoverActualParent.W C<EvenCoverActualParent.W (parent g) := by
    rw [hfee,hpr]
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    have hp : 1≤(2:ℕ)^(3+j) := by
      have hh : 0<(2:ℕ)^(3+j) := by positivity
      omega
    have hm := Nat.mul_le_mul_right C hp
    omega
  refine ⟨C,?_⟩
  change 0<C ∧ 2^(3+j)*C<parent (t+3^O*(b+12)+3^O*v) ∧ C%9=1 ∧
    EvenCoverActualParent.W C=81000*C ∧
    EvenCoverActualParent.W C<EvenCoverActualParent.W (parent (t+3^O*(b+12)+3^O*v)) ∧
    shortcutStep^[58+29*j] C=parent (t+3^O*(b+12)+3^O*v) ∧
    shortcutStep^[58+29*j] (9*C-1)=9*parent (t+3^O*(b+12)+3^O*v)-1
  rw [←hg]
  exact ⟨hd.1,hsmall,hd.2.1,hfee,hcost,hct.1.trans hq.symm,by rw [hq];exact hct.2⟩

private theorem label {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (h x : ℕ) : P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

/-- One strictly lower original-rank purchase pays both arms on every
grade of the arbitrary-shrink progression. -/
theorem pure_payment_progression (j : ℕ) :
    ∃ r : ℕ, ∀ v : ℕ, ∀ {P : ℕ → Prop},
      (∀ x,P x ↔ P (shortcutStep x)) →
      let b := parent (r+3^(39+19*j)*v)
      TriplingAgreementBelowWith EvenCoverActualParent.W P b →
        (P b ↔ P (9*b-1)) := by
  obtain ⟨r,hr⟩ := pure_progression j
  refine ⟨r,?_⟩
  intro v P inv
  dsimp only
  intro below
  obtain ⟨C,pos,small,unit,fee,cost,lo,hi⟩ := hr v
  have buy := below C pos unit cost
  have left := label inv (58+29*j) C
  have right := label inv (58+29*j) (9*C-1)
  rw [lo] at left
  rw [hi] at right
  exact left.symm.trans (buy.trans right)

#print axioms pure_progression
#print axioms pure_payment_progression
end CollatzConjecture.PureDirectArbitraryShrink

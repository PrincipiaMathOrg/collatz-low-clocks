import Collatz.Community.Ledger.TriplingLowerFirstDeepRelease
import Collatz.Community.Ledger.TriplingLowerFirstSignedGrade

namespace CollatzConjecture.TriplingLowerFirstPhysicalAgreement
open Function
open private label from Collatz.Community.Ledger.TriplingLowerFirstSignedGrade

private theorem middle_pos {m w : ℕ} (h : 9 * m = 1 + 4 * w) : 0 < m := by omega

/-- On the physical second-clock row, paying its single endpoint is equivalent
to the ranked comparison at the original parent for every compatible weight. -/
theorem parent_iff {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {u B m w j : ℕ}
    (physical : u=935833603+1549681956*j) (parent : 2048*(2^40*u)=81*B+509)
    (inner : 3^29*u=1+4*m) (second : 9*m=1+4*w)
    (below : TriplingAgreementBelowWith W P B) : (P B ↔ P (9*B-1)) ↔ (P w ↔ P 1) := by
  let C:=2^40*u
  let s:=1411467665517159063+2337302235907620864*j
  have shape : C=1+729*s := by dsimp [C,s];rw [physical];ring
  have bb : B=19+18432*s := by dsimp [s];rw [physical] at parent;nlinarith only [parent]
  have pos : 0<u := by rw [physical];positivity
  have tern : C%729=1 := by rw [shape];clear * -s;omega
  have fixed:=TriplingLowerFirstSignedGaps.comparison_iff_fixed_gap hp hw tern parent
    (i:=12) (l:=2) (v:=u) rfl pos (by decide) (Or.inr (Or.inl rfl)) below
  change (P (3^30*u-1) ↔ P 1) ∧ ((P (9*C-1) ↔ P 1) ↔ (P (3^30*u-7) ↔ P (3^30*u-1))) at fixed
  have mpos := middle_pos second
  have quad : 3^30*u-7=4*(3*m-1) := by
    have e : 3^30*u=3+12*m := by nlinarith only [inner]
    rw [e];clear * -mpos;omega
  have q:=label hp 2 (2^2*(3*m-1))
  rw [shortcutFork_halvings 2] at q
  have wq:=label hp 2 (3*m-1)
  rw [ClockTwo4510ThirdClockNeighbor.thirdClock m 2 w (by decide) second] at wq
  have target : P (3^30*u-7) ↔ P w := quad.symm ▸ q.trans wq
  have l : shortcutStep^[11] B=9*C-1 := by
    rw [show B=19+2^11*(9*s) by rw [bb];ring,shortcutIterate_add_pow,
      show shortcutStep^[11] 19=8 by decide,show shortcutSlope 11 19=729 by decide,shape]
    clear * -s;omega
  have r : shortcutStep^[11] (9*B-1)=C := by
    rw [show 9*B-1=170+2^11*(81*s) by rw [bb];clear * -s;omega,shortcutIterate_add_pow,
      show shortcutStep^[11] 170=1 by decide,show shortcutSlope 11 170=9 by decide,shape];ring
  have cli:=label hp 40 C
  change P C ↔ P (shortcutStep^[40] (2^40*u)) at cli
  rw [shortcutFork_halvings] at cli
  have cost : 38*u<B := by nlinarith only [parent,pos]
  have pid:=TriplingInitialInterval38.initial_interval hp hw below pos (cost.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have bl:=label hp 11 B
  have br:=label hp 11 (9*B-1)
  rw [l] at bl;rw [r] at br
  have right := br.trans (cli.trans pid)
  constructor
  · intro h
    exact (target.symm.trans (fixed.2.mp (bl.symm.trans (h.trans right)))).trans fixed.1
  · intro h
    exact (bl.trans (fixed.2.mpr ((target.trans h).trans fixed.1.symm))).trans right.symm

/-- Every deep valuation contributes arbitrarily large actual parents on the
hard sign of the lower-first branch. The choice is independent of the invariant
and of the induction weight. -/
theorem arbitrarily_large (g L : ℕ) (depth : 42≤g) :
    ∃ u k v B m w : ℕ, L<u ∧ L<k ∧ L<B ∧ Odd u ∧ (3^(g+1)*u)%4=1 ∧
    B%288=19 ∧ v=935833603+1549681956*k ∧ 2048*(2^40*v)=81*B+509 ∧
    3^29*v=1+4*m ∧ 9*m=1+4*w ∧ w+1=3*(2^g*u) ∧
    ∀ {P : ℕ→Prop} {W : ℕ→ℕ}, (∀ x,P x ↔ P (shortcutStep x)) →
      TriplingRaisedWeightCompatible W → TriplingAgreementBelowWith W P B →
      (P B ↔ P (9*B-1)) := by
  let n:=8+(17*((g+1)/3)+99)/100
  obtain ⟨a,oa,ha,occ,pay⟩:=TriplingLowerFirstDeepRelease.occupied_paid g depth
  obtain ⟨u,k,v,B,m,w,ul,kl,au,uc,phys,par,inn,sec,sh⟩:=occ L
  obtain ⟨z,_,_,_,pw⟩:=pay u k v B m w au uc phys par inn sec sh
  have uc4 : u ≡ a [MOD 4] := uc.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_add_left 2 n))
  have uc2 : u%2=a%2 := uc4.of_dvd (by decide : 2∣4)
  have hard : (3^(g+1)*u)%4=1 :=
    calc (3^(g+1)*u)%4 = (3^(g+1)*a)%4 := uc4.mul_left (3^(g+1))
         _ = 1 := ha
  have bb : B=26016172010812275849235+43081154812249267765248*k := by
    rw [phys] at par;linarith only [par]
  have large : L<B := by rw [bb];clear * -kl;omega
  have residue : B%288=19 := by rw [bb,Nat.add_mod,Nat.mul_mod];norm_num
  refine ⟨u,k,v,B,m,w,ul,kl,large,Nat.odd_iff.mpr (uc2.trans (Nat.odd_iff.mp oa)),
    hard,residue,phys,par,inn,sec,sh,?_⟩
  intro P W hp hw below
  exact (parent_iff hp hw phys par inn sec below).mpr (pw hp hw below)


/-- Every member of this ternary progression is already paid by any later
budget that can afford its parent. No binary phase is imposed on the site. -/
theorem earlier_site {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (s B : ℕ)
    (small : 69097326823061543614483+172324619248997071060992*s<W B)
    (below : TriplingAgreementBelowWith W P B) : P (95952302302757690651960+3^49*s) ↔ P 1 := by
  let x : TriplingAffineRoute.Form := (69097326823061543614483,172324619248997071060992)
  let b:=TriplingAffineRoute.value x s
  let v:=2485515559+6198727824*s
  let m:=42645467690114529178649+106355257435830013151148*s
  have cheap : W b < W B := (TriplingAffineRoute.light_sound hw (c:=x) (by decide) s).trans_lt small
  have sub : TriplingAgreementBelowWith W P b := fun i ho ha hc => below i ho ha (hc.trans cheap)
  have bp : 0<b := by dsimp [b,x,TriplingAffineRoute.value];positivity
  have ba : b%9=1 := by dsimp [b,x,TriplingAffineRoute.value];rw [Nat.add_mod,Nat.mul_mod];norm_num
  have vq : v=935833603+1549681956*(1+4*s) := by dsimp [v];ring
  have par : 2048*(2^40*v)=81*b+509 := by dsimp [v,b,x,TriplingAffineRoute.value];ring
  have inn : 3^29*v=1+4*m := by dsimp [v,m];ring
  have sec : 9*m=1+4*(95952302302757690651960+3^49*s) := by dsimp [m];ring
  exact (parent_iff hp hw vq par inn sec sub).mp (below b bp ba cheap)

#print axioms earlier_site
#print axioms parent_iff
#print axioms arbitrarily_large
end CollatzConjecture.TriplingLowerFirstPhysicalAgreement

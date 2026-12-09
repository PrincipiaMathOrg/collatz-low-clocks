import Collatz.Community.Ledger.TriplingLowerFirstShortGap

namespace CollatzConjecture.TriplingLowerFirstShortOddSign
open Function
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private affine from Collatz.Community.Ledger.TriplingLowerFirstMiddleGate

private theorem adjacent {P : ℕ→Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    {x h u : ℕ} (shape : x=2^h*u) (odd : Odd u) :
    ((3^h*u)%4=1 → (P (9*x-1) ↔ P (3*x-1))) ∧
    ((3^h*u)%4=3 → (P (9*x-1) ↔ P (8*x-1))) := by
  let q:=3^h*u
  have crest (n : ℕ) (pos : 0<n) : P (n*x-1)↔P (n*q-1) := by
    have l:=label hp (adaptive_odd_shift h (n*u) (Nat.mul_pos pos odd.pos))
    have a : 2^h*(n*u)=n*x := by rw [shape];ring
    have b : 3^h*(n*u)=n*q := by dsimp only [q];ring
    rwa [a,b] at l
  have xp : 0<x := shape ▸ Nat.mul_pos (by positivity) odd.pos
  have eight := label hp (adaptive_odd_shift 3 x xp)
  change P (8*x-1)↔P (27*x-1) at eight
  constructor
  · intro sign
    have ph : (3*q)%4=3 := by rw [Nat.mul_mod];change (3*((3^h*u)%4))%4=3;rw [sign]
    have free:=adaptive_free_phase hp ph
    change P (3*q-1)↔P (3*(3*q)-1) at free
    rw [show 3*(3*q)=9*q by ring] at free
    exact (crest 9 (by decide)).trans (free.symm.trans (crest 3 (by decide)).symm)
  · intro sign
    have ph : (9*q)%4=3 := by rw [Nat.mul_mod];change (1*((3^h*u)%4))%4=3;rw [sign]
    have free:=adaptive_free_phase hp ph
    change P (9*q-1)↔P (3*(9*q)-1) at free
    rw [show 3*(9*q)=27*q by ring] at free
    exact (crest 9 (by decide)).trans (free.trans ((crest 27 (by decide)).symm.trans eight.symm))

/-- On the entire odd gap of the undivided cofactor, the lower adjacent crest
and the pure scalar 9c are funded at the original price. Only the indicated
odd-part sign needs a comparison, with the pure scalar 27c. -/
theorem reduce {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {k v B m w r c Z x h u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w) (hard : w+1=6*(1+4*r))
    (cofactor : 4*c=3*r+1) (gap : 9*c=4*Z+1) (oz : Odd Z) (centre : 2*x=3*Z+1)
    (shape : x=2^h*u) (odd : Odd u) (below : TriplingAgreementBelowWith W P B) :
    (P (3*x-1)↔P 1) ∧ (P (9*c)↔P 1) ∧
    ((P B↔P (9*B-1)) ↔ ((3^h*u)%4=3 → (P (27*c)↔P 1))) := by
  have last : r%4=1 := by clear * -cofactor;omega
  have cp : 0<c := by clear * -gap;omega
  have zroute := TriplingLowerFirstShortGap.parent_gap hp hw physical parent inner second hard last
    cofactor cp (p:=0) (by simp) (by simpa using gap) below
  have zodd:=Nat.odd_iff.mp oz
  have cr : c=5+8*(c/8) := by clear * -gap zodd;omega
  let j:=c/8
  have xd : x=17+27*j := by dsimp only [j];linarith only [centre,gap,cr]
  have zrep : Z=11+18*j := by dsimp only [j];linarith only [gap,cr]
  have nx : shortcutStep^[1] Z=x := by
    rw [zrep,xd];exact affine (by decide) (by decide) (by decide) j
  have upper : shortcutStep^[1] (9*Z+2)=9*x-1 := by
    rw [show 9*Z+2=101+162*j by rw [zrep];ring,
      show 9*x-1=152+243*j by rw [xd];clear * -j;omega]
    exact affine (by decide) (by decide) (by decide) j
  have pure : shortcutStep^[3] (9*c)=x := by
    rw [show 9*c=45+72*j by dsimp only [j];linarith only [cr],xd]
    exact affine (by decide) (by decide) (by decide) j
  have vp : 0<v := by rw [physical];positivity
  have fee : 38*(2^31*v-1)<B := (Nat.mul_le_mul_left 38 (Nat.sub_le (2^31*v) 1)).trans_lt (by linarith only [vp,parent])
  have donor := TriplingInitialInterval38.initial_interval hp hw below
    (show 0<2^31*v-1 by clear * -vp;omega) (fee.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have grade := (label hp (adaptive_odd_shift 31 v vp)).symm.trans donor
  have cv : 512*c=3^31*v+35 := by linarith only [cofactor,inner,second,hard]
  have hit : shortcutStep^[12] (3^31*v-1)=3*x-1 := by
    rw [show 3^31*v-1=2524+4096*j by apply Nat.sub_eq_of_eq_add;dsimp only [j];linarith only [cv,cr],
      show 3*x-1=50+81*j by rw [xd];clear * -j;omega]
    exact affine (by decide) (by decide) (by decide) j
  have lo := (label hp hit).symm.trans grade
  have base := (label hp pure).trans ((label hp nx).symm.trans zroute.1)
  have equiv : (P B↔P (9*B-1)) ↔ (P (9*x-1)↔P 1) := by
    constructor
    · intro b
      exact (label hp upper).symm.trans ((zroute.2.mp b).symm.trans zroute.1)
    · intro b
      exact zroute.2.mpr (zroute.1.trans ((label hp upper).trans b).symm)
  obtain ⟨easy,other⟩:=adjacent hp shape odd
  have eq : 8*x-1=27*c := by apply Nat.sub_eq_of_eq_add;linarith only [centre,gap]
  rw [eq] at other
  have o:=Nat.odd_iff.mp ((Odd.pow (by decide : Odd (3:ℕ))).mul odd : Odd (3^h*u))
  refine ⟨lo,base,equiv.trans ⟨fun ans sign=>(other sign).symm.trans ans,?_⟩⟩
  intro remaining
  by_cases s : (3^h*u)%4=3
  · exact (other s).trans (remaining s)
  · exact (easy (by clear * -o s;omega)).trans lo

#print axioms reduce
end CollatzConjecture.TriplingLowerFirstShortOddSign

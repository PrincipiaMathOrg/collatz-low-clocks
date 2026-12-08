import Collatz.Community.Ledger.TriplingLowerFirstEvenFour

/-! A ternary back-trace reaches a strictly smaller physical lower-first parent.
The source has binary height four and its parent is admitted and light. -/
namespace CollatzConjecture.TriplingLowerFirstTernaryReturn
open Function
open private a b h label arms end_h from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private abbrev site (n : ℕ) := 2^40*(160992625+387420489*n)
private abbrev visitor (n : ℕ) := 251184625821423243360383+604462909807314587353088*n
private abbrev ksite (r : ℕ) := 122491+279936*r

private theorem affine (x s t j : ℕ) : shortcutStep^[j] (x+2^j*(s*t))=
    shortcutStep^[j] x+shortcutSlope j x*(s*t) := shortcutIterate_add_pow _ _ _

set_option maxHeartbeats 2400000 in
private theorem prefix_visit (n : ℕ) : shortcutStep^[39] (visitor n)=81*site n-17 := by
  rw [show visitor n=251184625821423243360383+2^39*(1099511627776*n) by unfold visitor;ring]
  rw [affine,show shortcutStep^[39] 251184625821423243360383=14338074317068173311983 by decide,
    show shortcutSlope 39 251184625821423243360383=31381059609 by decide]
  unfold site;omega

private theorem middle (r : ℕ) : shortcutStep^[5] (9*h r-1)=shortcutStep^[6] (ksite r) := by
  rw [show 9*h r-1=551213+2^5*(39366*r) by unfold h;omega,
    show ksite r=122491+2^6*(4374*r) by unfold ksite;ring,affine,affine,
    show shortcutStep^[5] 551213=155029 by decide,show shortcutSlope 5 551213=9 by decide,
    show shortcutStep^[6] 122491=155029 by decide,show shortcutSlope 6 122491=81 by decide];ring

private theorem last (r : ℕ) : shortcutStep^[3] (9*ksite r-1)=81*a r-17 := by
  rw [show 9*ksite r-1=1102418+2^3*(314928*r) by unfold ksite;omega,affine,
    show shortcutStep^[3] 1102418=413407 by decide,show shortcutSlope 3 1102418=3 by decide]
  unfold a;omega

private theorem chart {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (r D : ℕ) (cap : b r≤D)
    (below : TriplingAgreementBelowWith W P D) :
    (P (b r) ↔ P (9*b r-1)) ↔ (P (81*a r-17) ↔ P 1) := by
  have bound := cap.trans ((extendedTriplingWeight_ge D).trans (hw.1 D))
  have wh : W (h r) ≤ h r := TriplingAffineRoute.light_sound hw (c:=(61246,139968)) (by decide) r
  have wk : W (ksite r) ≤ ksite r := TriplingAffineRoute.light_sound hw (c:=(122491,279936)) (by decide) r
  have gh:=below (h r) (by unfold h;omega) (by unfold h;omega)
    (wh.trans_lt ((show h r<b r by unfold h b;omega).trans_le bound))
  have gk:=below (ksite r) (by unfold ksite;omega) (by unfold ksite;omega)
    (wk.trans_lt ((show ksite r<b r by unfold ksite b;omega).trans_le bound))
  have mid:= (label hp (middle r)).trans (label hp (rfl : shortcutStep^[6] (ksite r)=_)).symm
  obtain ⟨la,ra⟩:=arms r
  have left:=(label hp la).trans ((label hp (end_h r)).symm.trans (gh.trans (mid.trans (gk.trans (label hp (last r))))))
  have cut : shortcutStep^[4] (a r)=319+729*r := by
    rw [show a r=2^4*(319+729*r) by unfold a;ring]
    exact shortcutFork_halvings _ _
  have right:=(label hp ra).trans ((label hp cut).trans (TriplingInitialInterval38.initial_interval hp hw below
    (by omega) ((show 38*(319+729*r)<b r by unfold b;omega).trans_le bound)))
  exact iff_congr left right

private theorem geometry {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {C B D : ℕ} (tr : C%729=1) (bin : 16∣C)
    (par : 2048*C=81*B+509) (cap : B≤D) (below : TriplingAgreementBelowWith W P D) :
    (P B ↔ P (9*B-1)) ↔ (P (81*C-17) ↔ P 1) := by
  let r:=C/11664
  have ac : C=a r := by dsimp [r,a];clear * -tr bin;omega
  have bc : B=b r := by rw [ac] at par;unfold a at par;unfold b;nlinarith only [par]
  rw [ac,bc]
  exact chart hp hw r D (bc ▸ cap) below

/-- Twenty-two odd inverses, followed by q consecutive odd inverses, connect
the original minus-seventeen arm to an admitted parent of strictly lower weight. -/
theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) (n q d B : ℕ)
    (parent : 2048*(2^40*(160992625+387420489*n))=81*B+509) (hq : 8≤q)
    (terminal : 251184625821423243360384+604462909807314587353088*n=3^q*d)
    (phase : (2^q*d)%531441=65) (below : TriplingAgreementBelowWith W P B) :
    let C:=2^40*(160992625+387420489*n)
    ∃ C' B' : ℕ, C'%32=16 ∧ C'%6561=1 ∧ 2048*C'=81*B'+509 ∧ B'%9=1 ∧
      C'<C ∧ W B'<W B ∧ shortcutStep^[q+39] (81*C'-17)=81*C-17 ∧
      (P (81*C'-17) ↔ P 1) ∧ (P B ↔ P (9*B-1)) := by
  let k:=2^q*d/531441
  let C':=1+6561*k
  let B':=19+165888*k
  have rep : 2^q*d=65+531441*k := by
    have h:=Nat.mod_add_div (2^q*d) 531441
    rw [phase] at h;exact h.symm
  clear_value k
  have id : 81*C'=2^q*d+16 := by dsimp [C'];rw [rep];ring
  have bin : C'%32=16 := by
    obtain ⟨f,hf⟩:=Nat.pow_dvd_pow 2 (show 5≤q by omega)
    rw [hf,Nat.mul_assoc] at id
    clear * -id;omega
  have tr : C'%6561=1 := by dsimp [C'];clear * -k;omega
  have par : 2048*C'=81*B'+509 := by dsimp [C',B'];ring
  have adm : B'%9=1 := by dsimp [B'];clear * -k;omega
  have dp : 0 < d := by by_contra! bad;have : d=0 := Nat.eq_zero_of_le_zero bad;subst d;simp at phase
  have discount : 6561*(2^q*d)≤256*(3^q*d) := by
    obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le hq
    have h:=Nat.mul_le_mul_right d (Nat.pow_le_pow_left (by decide : 2≤3) s)
    rw [pow_add,pow_add];nlinarith only [h]
  have earlier : C'<site n := by unfold site;rw [←terminal] at discount;nlinarith only [discount,id,Nat.zero_le n]
  have bp : B'<B := by unfold site at earlier;nlinarith only [earlier,par,parent]
  have light : W B'≤B' := TriplingAffineRoute.light_sound hw (c:=(19,165888)) (by decide) k
  have wt:=light.trans_lt (bp.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have purchased:=below B' (by dsimp [B'];positivity) adm wt
  have donor: P (81*C'-17) ↔ P 1 := (geometry hp hw
    (C:=C') (by dsimp [C'];clear * -k;omega) (by clear * -bin;omega) par bp.le below).mp purchased
  have origin : 81*C'-17=2^q*d-1 := by rw [id];omega
  have dest : 3^q*d-1=visitor n := by rw [←terminal];unfold visitor;clear * -n;omega
  have link : shortcutStep^[q+39] (81*C'-17)=81*site n-17 := by
    rw [show q+39=39+q by omega,iterate_add_apply,origin,adaptive_odd_shift q d dp,dest,prefix_visit]
  have openPair := (label hp link).symm.trans donor
  have finished : P B ↔ P (9*B-1) := (geometry hp hw (C:=site n)
    (by unfold site;clear * -n;omega) (by exact ⟨2^36*(160992625+387420489*n),by unfold site;ring⟩)
    parent le_rfl below).mpr openPair
  exact ⟨C',B',bin,tr,par,adm,earlier,wt,link,donor,finished⟩

/-- An explicit nonempty progression of the q=8 applications. -/
theorem eight (t : ℕ) :
    let n:=2485418865+3486784401*t
    let d:=228980874787239417195317569664+321236373250909071617512439808*t
    251184625821423243360384+604462909807314587353088*n=3^8*d ∧ (2^8*d)%531441=65 := by
  dsimp only
  constructor
  · ring
  · rw [show 2^8*(228980874787239417195317569664+321236373250909071617512439808*t)=65+531441*(110302185841012061173302959+154742504910672534362390528*t) by ring];omega

#print axioms agreement
#print axioms eight
end CollatzConjecture.TriplingLowerFirstTernaryReturn

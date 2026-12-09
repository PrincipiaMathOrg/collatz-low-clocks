import Collatz.Community.Ledger.TriplingClockFourCofactors

namespace CollatzConjecture
open Function TriplingClockFourCofactors
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem row150Connector {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a h c b s n : ℕ) (data : shortcutStep^[h] a=b ∧ shortcutSlope h a*c=s) :
    P (a+2^h*c*n) ↔ P (b+s*n) := by
  have lab (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply']; exact (ih x).trans (hp _)
  have l := lab h (a+2^h*(c*n))
  rw [shortcutIterate_add_pow,data.1,←Nat.mul_assoc (shortcutSlope h a) c n,data.2] at l
  simpa only [Nat.mul_assoc] using l

private theorem row150Regular {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (l : ℕ)
    (h1 : (1095319+2359296*l)%4782969≠1) (hm : (1095319+2359296*l)%4782969≠4782952)
    (below : TriplingAgreementBelowWith W P (1386262+2985984*l)) :
    P (438623+944784*l) ↔ P 1 := by
  have base : 1386262+2985984*l≤W (1386262+2985984*l) :=
    (extendedTriplingWeight_ge _).trans (hw.1 _)
  have p1 : W (584830+1259712*l)≤(584830+1259712*l) := TriplingAffineRoute.light_sound hw (by decide : TriplingAffineRoute.light (584830,1259712)=true) l
  have g1 := below (584830+1259712*l) (by omega) (by omega) (p1.trans_lt
    ((show (584830+1259712*l)<1386262+2985984*l by omega).trans_le base))
  rw [show 9*(584830+1259712*l)-1=5263469+11337408*l by omega] at g1
  have p2 : W (1095319+2359296*l)≤(1095319+2359296*l) := by
    apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
    simp only [extendedTriplingWeight]
    split_ifs <;> omega
  have g2 := below (1095319+2359296*l) (by omega) (by omega) (p2.trans_lt
    ((show (1095319+2359296*l)<1386262+2985984*l by omega).trans_le base))
  rw [show 9*(1095319+2359296*l)-1=9857870+21233664*l by omega] at g2
  have p3 : W (6418+13824*l)≤(6418+13824*l) := TriplingAffineRoute.light_sound hw (by decide : TriplingAffineRoute.light (6418,13824)=true) l
  have g3 := below (6418+13824*l) (by omega) (by omega) (p3.trans_lt
    ((show (6418+13824*l)<1386262+2985984*l by omega).trans_le base))
  rw [show 9*(6418+13824*l)-1=57761+124416*l by omega] at g3
  have c0 := row150Connector hp 584830 2 314928 438623 944784 l (by decide)
  have c1 := row150Connector hp 9857870 12 5184 5263469 11337408 l (by decide)
  have c2 := row150Connector hp 1095319 9 4608 57761 124416 l (by decide)
  have paid := TriplingInitialInterval38.initial_interval hp hw below (n:=6418+13824*l)
    (by omega) ((show 38*(6418+13824*l)<1386262+2985984*l by omega).trans_le base)
  exact c0.symm.trans (g1.trans (c1.symm.trans (g2.symm.trans (c2.trans (g3.symm.trans paid)))))

private theorem row150PlusOne {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (1264189376278+1586874322944*t)) : P (399997419839+502096953744*t) ↔ P 1 := by
  obtain ⟨y,pos,cap,path⟩ := relative_route_sound hp hw
    (parent:=(1264189376278,1586874322944)) (start:=(399997419839,502096953744)) (fee:=38)
    (w:=[3,0,0,3,0,3,3,0,0,3,0,3,0,3,3,3,3,3,3,3,3,3,3,3,3,3]) (by decide) t below
  exact path.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (cap.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

private theorem row150MinusSeventeen {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (833583609622+1586874322944*t)) : P (263751063983+502096953744*t) ↔ P 1 := by
  obtain ⟨y,pos,cap,path⟩ := relative_route_sound hp hw
    (parent:=(833583609622,1586874322944)) (start:=(263751063983,502096953744)) (fee:=38)
    (w:=[3,0,0,3,0,3,3,0,0,3,0,0,0,3,3,3,5,1,1,1,3,3]) (by decide) t below
  exact path.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (cap.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

/-- On the entire physical k=150+324l ray the upper label is funded at the original rank. -/
theorem deep3862ComplementSix150Mod324UpperPaid {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (l : ℕ) (below : TriplingAgreementBelowWith W P (1386262+2985984*l)) :
    P (438623+944784*l) ↔ P 1 := by
  by_cases e0 : (1095319+2359296*l)%4782969=1
  · have hl : l=423374+531441*(l/531441) := by omega
    rw [show 438623+944784*l=399997419839+502096953744*(l/531441) by omega]
    apply row150PlusOne hp hw
    rwa [←show 1386262+2985984*l=1264189376278+1586874322944*(l/531441) by omega]
  by_cases e1 : (1095319+2359296*l)%4782969=4782952
  · have hl : l=279165+531441*(l/531441) := by omega
    rw [show 438623+944784*l=263751063983+502096953744*(l/531441) by omega]
    apply row150MinusSeventeen hp hw
    rwa [←show 1386262+2985984*l=833583609622+1586874322944*(l/531441) by omega]
  exact row150Regular hp hw l e0 e1 below

/-- The original physical parent comparison on k=150 modulo 324, at all binary depths. -/
theorem deep3862ComplementSix150Mod324ParentAgreement {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (k : ℕ) (row : k%324=150) (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (3862+9216*k) ↔ P (9*(3862+9216*k)-1) := by
  have eqn : k=150+324*(k/324) := by omega
  have u := deep3862ComplementSix150Mod324UpperPaid hp hw (k/324)
    (by rwa [←show 3862+9216*k=1386262+2985984*(k/324) by omega])
  have low := lower_two hp hw k (by omega) below
  have hv : Odd (6517+15552*k) := ⟨3258+7776*k,by omega⟩
  have h := (triplingAgreement_iff_lowClockSecondaryWidthOne hp
    (d:=1) (δ:=0) (g:=3) (s:=4) (u:=1931+4608*k) (v:=6517+15552*k) (w:=611+1458*k)
    (by decide) (by decide) (by decide) (by decide) hv (by omega) (by omega) (by decide) (by decide)).mpr
  rw [show 438623+944784*(k/324)=1+2*(611+1458*k) by omega] at u
  simpa only [show 2^1*(1931+4608*k)=3862+9216*k by omega] using h (u.trans low.symm)

#print axioms deep3862ComplementSix150Mod324UpperPaid
#print axioms deep3862ComplementSix150Mod324ParentAgreement
end CollatzConjecture

import Collatz.Ledger.TriplingResonantShortPhase
import Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute
import Mathlib
import Collatz.Community.Ledger.TriplingTiedEvenWidthFourteen
import Collatz.Community.Ledger.TriplingTiedSixExit
import Collatz.Community.Ledger.TriplingTiedHalfParent

/-! The routes below are restrictions of the existing initial-interval certificate
to its physical donor progression. Their costs fit the original width-ten parent.
No claim of a smaller universal interval multiplier is made. -/
namespace CollatzConjecture.TriplingTiedWidthTenPure
open TriplingOriginalBudgetIntervalRoute

private def route (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private def rows : Array (ℕ × ℕ × List ℕ) := #[
  (4,8,route "OOHH"),
  (0,512,route "OOHOOODDDGOOOHHIDIIIIDDDIIRHHOHOOOOOOOHODDIIIIIIRHH"),
  (256,512,route "OOHOOOOOHHIDIII"),
  (384,1024,route "OOHOOOOOOHHIDIIII"),
  (896,1024,route "OOHOOODDDGOOOHHIDIIIIDDDIIRHHOHOOOOOOOOHODDIIIIIIIRHH"),
  (128,512,route "ODGOHOHOOOOHODDIIIIDDIDROOHHHHHH"),
  (704,1024,route "OOHOOOOHOHHI"),
  (192,4096,route "OOHOOOOHODDIIIIDGOHHOHHHOHHODDDDDDIIIIIRHH"),
  (2240,4096,route "OOHODDIIIGHOOOHHOHHOOOHHIDIR"),
  (3264,4096,route "OOHOOOOHOHOHH"),
  (1216,4096,route "OOHOOOOHOHOHODDIDDIDROOHHHOH"),
  (448,1024,route "OOHODDIIIGHOOOHHOHHOHHI"),
  (960,1024,route "OOHODDIIIGHOOOHHOHHOHODDIDDDDIDIIDIDROOHODDIRHORH"),
  (64,256,route "OOHOOOOHHI"),
  (1376,2048,route "OOHOOOHOOOHODDIIDDDDIDIIIDROOOHHHOHHH"),
  (352,2048,route "OOHOOOHOOOHHIDII"),
  (864,2048,route "OOHOOOHODDIIIDGOHHIDIIGHOHOOHHHHHHII"),
  (1888,4096,route "OOHOOOHOOOOHODDIIIDDDDIDIIIDROOOHHHOHHH"),
  (3936,4096,route "OOHOOOHOOOOHHIDIII"),
  (96,1024,route "OOHOOOHOOHHI"),
  (608,1024,route "ODGOHOHOOHODDIRHOOHHIDIDDIIGHOHHHOHHI"),
  (224,256,route "OOHODDIIIGIDGOHOHOOHHHHHHIIDDIIGHOHHHHI"),
  (32,128,route "OOHOOOHH"),
  (48,64,route "OOHOOHH"),
  (16,64,route "OOHOOHODDIIDDIDDDIIRHH"),
  (8,16,route "OOHOH"),
  (2,32,route "OOOHODDIIIIGHOOHHHHI"),
  (50,64,route "OOOHOHH"),
  (18,64,route "OOOHOHODDDDDDDDIIRHHOHOHHH"),
  (10,16,route "OOOHH"),
  (22,64,route "OOOOOHHIDIII"),
  (694,2048,route "OOOOOHODDIIIIIDDIDGOHOOOHHHOHOOHODDIRHOOHODDIIIIDIDIIDIDDIIGHOHHHOHHHHHH"),
  (1718,2048,route "ODGOHHOHHIDDGOOHOHHHHIDGOHHIDIIDIDDDIIIRHHHI"),
  (182,4096,route "OOOOOHOOHOHHH"),
  (2230,4096,route "ODGOHHOHHOHODDIIDGOHHHHHHHH"),
  (3254,8192,route "ODGOHHIDIIGHOHOOOHHIDIDGOHOHHOOOOHHIDIIIIDIDDDIIIRHHHI"),
  (7350,8192,route "OOOOOHOOHOHOHHI"),
  (1206,4096,route "OOOOOHOOHODDIIDGOHHHHOHODDIIDDIIDROOOOHODDIIIRHHH"),
  (438,1024,route "ODGOHHOHHOHOHHI"),
  (950,1024,route "ODGOHHIDIIGHOHOOOHHIDIDGOHOHHOHHIDIDIDDDIIIRHHHI"),
  (54,256,route "ODGOHHOHHOHHI"),
  (374,1024,route "OOOOOHOHOHODDIDDIDIDDDDIIRHHOHOHOHHI"),
  (886,1024,route "OOOOOHOHOHHI"),
  (118,1024,route "ODGOHHOHHOOOHHIDIR"),
  (630,1024,route "OOODDDGOOOHHHHORDIDIDIIDIDDIIGHOHHHOHHHHHH"),
  (246,256,route "OOOOOHOHHI"),
  (6,256,route "OOOOOOOHHIDIIIII"),
  (134,256,route "OOOOOOOHODDIIIIIIIIDDDIDGOHOOHHOHHHHHHH"),
  (198,256,route "ODGIDGOHHHHHOHHHHI"),
  (70,256,route "ODGOHHIDIIGHOHOOOOHODDIIIRHHHI"),
  (358,512,route "ODGOHHOHOHHHH"),
  (102,512,route "OOOOOOHODDIIIIIIDDIDGOHOOOHHHOOHODDIRHOOHODDIIIIDIIDIDDIIGHOHHHOHHHHIII"),
  (230,256,route "ODGOHHIDIIGHOHOOOOOHODDIIIIRHHHH"),
  (38,128,route "OOOOOOHHIDIIII"),
  (174,512,route "ODGOHHIDIIGHOHOOHOHHHHII"),
  (430,1024,route "OOOOHODDIIIIDDIDGOHOOOHHHHORHH"),
  (942,2048,route "OOOOHOOHODDIIDGOHHIDIIGHOHOHHOHHIDDDIIIDIIIIRH"),
  (1966,2048,route "OOOOHODDIIIIDDIDGOHOOOHHHHORHH"),
  (46,256,route "OOOOHOOHHI"),
  (110,128,route "OOOOHODDIIIIDDIDGOHOOOHHHHORHODDDDIDIDDIRHORH"),
  (14,128,route "OOOOHOHH"),
  (206,512,route "OOOOHOHOHH"),
  (462,512,route "OOOOHOHOHODDIDDIDROOHHH"),
  (78,512,route "OOOOHOHGIDDIDIDDIRHORH"),
  (846,1024,route "OODDDGOOOHHHHOROOHODDIRHI"),
  (334,1024,route "OOOOHOHGIDDIDIDDIRHORH"),
  (30,32,route "OOOOHHI"),
  (1,2,route "OH")]

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private theorem checked (i : Fin rows.size) :
    checkBudgetRoute (27+486*rows[i].1) (486*rows[i].2.1) 37 38 rows[i].2.2=true := by
  revert i; decide +kernel

private inductive CoverTree
  | leaf (index : ℕ)
  | split (lo hi : CoverTree)

private def coverTree : CoverTree :=
  (.split (.split (.split (.split (.split (.split (.split (.split (.split (.leaf 1) (.leaf 2)) (.split (.leaf 5) (.split
  (.leaf 3) (.leaf 4)))) (.split (.leaf 13) (.split (.split (.split (.split (.leaf 7) (.leaf 8)) (.split (.leaf 10) (.leaf
  9))) (.leaf 6)) (.split (.leaf 11) (.leaf 12))))) (.split (.leaf 22) (.split (.split (.split (.leaf 19) (.leaf 20))
  (.split (.split (.leaf 15) (.leaf 14)) (.split (.leaf 16) (.split (.leaf 17) (.leaf 18))))) (.leaf 21)))) (.split (.leaf
  24) (.leaf 23))) (.leaf 25)) (.leaf 0)) (.split (.split (.split (.leaf 26) (.split (.leaf 28) (.leaf 27))) (.leaf 29))
  (.split (.split (.split (.split (.split (.leaf 46) (.leaf 47)) (.split (.leaf 49) (.leaf 48))) (.split (.leaf 53)
  (.split (.split (.leaf 51) (.leaf 50)) (.leaf 52)))) (.split (.leaf 30) (.split (.split (.leaf 40) (.split (.split
  (.split (.split (.leaf 33) (.leaf 34)) (.split (.leaf 37) (.split (.leaf 35) (.leaf 36)))) (.split (.leaf 31) (.leaf
  32))) (.split (.leaf 38) (.leaf 39)))) (.split (.split (.split (.leaf 43) (.leaf 44)) (.split (.leaf 41) (.leaf 42)))
  (.leaf 45))))) (.split (.split (.split (.leaf 60) (.split (.split (.leaf 63) (.split (.leaf 65) (.leaf 64))) (.split
  (.leaf 61) (.leaf 62)))) (.split (.split (.leaf 58) (.split (.leaf 54) (.split (.leaf 55) (.split (.leaf 56) (.leaf
  57))))) (.leaf 59))) (.leaf 66))))) (.leaf 67))

private def CoverTree.valid : CoverTree → ℕ → ℕ → Bool
  | .leaf i, r, m => if h : i < rows.size then decide (rows[i].1 = r ∧ rows[i].2.1 = m) else false
  | .split lo hi, r, m => lo.valid r (2*m) && hi.valid (r+m) (2*m)

private theorem CoverTree.sound (tree : CoverTree) : ∀ r m,
    tree.valid r m = true → ∀ q, ∃ i : Fin rows.size, ∃ a : ℕ,
      r+m*q = rows[i].1 + rows[i].2.1*a := by
  induction tree with
  | leaf i =>
    intro r m pass q
    simp only [CoverTree.valid] at pass
    split at pass
    next h =>
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true pass
      exact ⟨⟨i,h⟩,q,rfl⟩
    next => contradiction
  | split lo hi left right =>
    intro r m pass q
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp pass
    rcases Nat.even_or_odd q with ⟨j,hq⟩ | ⟨j,hq⟩
    · obtain ⟨i,a,eqn⟩ := left r (2*m) l j
      exact ⟨i,a,by rw [←eqn,hq]; ring⟩
    · obtain ⟨i,a,eqn⟩ := right (r+m) (2*m) h j
      exact ⟨i,a,by rw [←eqn,hq]; ring⟩

private theorem complete (k : ℕ) :
    ∃ i : Fin rows.size, ∃ q : ℕ, k=rows[i].1 + rows[i].2.1*q := by
  simpa only [zero_add,one_mul] using
    coverTree.sound 0 1 (by decide +kernel) k

/-- Every donor on the physical width-ten progression is paid at the original rank. -/
theorem donorPaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (k : ℕ) (below : TriplingAgreementBelowWith W P (1027+18432*k)) :
    P (27+486*k) ↔ P 1 := by
  obtain ⟨i,q,hk⟩ := complete k
  have eqn : 27+486*k=(27+486*rows[i].1)+(486*rows[i].2.1)*q := by
    rw [hk]; ring
  have ge := (extendedTriplingWeight_ge (1027+18432*k)).trans (hw.1 _)
  have budget : 37*((27+486*rows[i].1)+(486*rows[i].2.1)*q)≤W (1027+18432*k) := by
    rw [←eqn]; omega
  obtain ⟨y,pos,price,lab⟩ := interval_route_sound_of_budget hp hw (checked i) q budget below
  rw [eqn]
  exact lab.trans (TriplingInitialInterval38.initial_interval hp hw below pos (price.trans_le budget))

/-- The pure central return is paid for every admitted odd width-ten cofactor. -/
theorem purePaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (ht : Odd t) (admitted : (3+1024*t)%9=1)
    (below : TriplingAgreementBelowWith W P (3+1024*t)) :
    P (1+81*t) ↔ P 1 := by
  have t9 : t%9=1 := by omega
  have t2 := Nat.odd_iff.mp ht
  have shape : t=1+18*(t/18) := by omega
  have base : 3+1024*t=1027+18432*(t/18) := by omega
  have paid := donorPaid hp hw (t/18) (by rwa [←base])
  rw [show 27+486*(t/18)=27*t by omega] at paid
  have same : shortcutStep (1+81*t)=shortcutStep (27*t) := by
    have even : Even (1+81*t) := by rw [Nat.even_iff];omega
    have odd : ¬Even (27*t) := by rw [Nat.even_iff];omega
    simp only [shortcutStep, ite_eq_left even, ite_eq_right odd]
    omega
  exact (hp (1+81*t)).trans ((Iff.of_eq (congrArg P same)).trans ((hp (27*t)).symm.trans paid))

#print axioms donorPaid
#print axioms purePaid
end CollatzConjecture.TriplingTiedWidthTenPure

namespace CollatzConjecture.TriplingTiedWidthTen
open Function
open private minusEightFundedPair from Collatz.Community.Ledger.TriplingTiedSixExit
open private chargedHalfParent from Collatz.Community.Ledger.TriplingTiedEvenWidthFourteen

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b h : ℕ} (hit : shortcutStep^[h] a=b) : P a ↔ P b := by
  subst b
  induction h generalizing a with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (hp a).trans ih

private theorem excludes {n d M a b : ℕ} (h : n%d=a) (hm : d∣M) (diff : b%d≠a) :
    n%M≠b := fun eq => diff ((congrArg (·%d) eq).symm.trans ((Nat.mod_mod_of_dvd _ hm).trans h))

/-- The complementary cofactor phase is a row of the existing short-phase chart. -/
private theorem freeOrShortPhase (t : ℕ) (ht : Odd t) :
    TriplingFreePhaseBase (1+108*t) ∨ TriplingResonantShortPhaseCovered (3+1024*t) := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨g,v,rep,ov⟩ := adaptive_exists_odd_part (41+81*a) (by omega)
  let q := 3^g*(3*v)
  have qodd : Odd q := (show Odd (3^g) from (by decide : Odd (3:ℕ)).pow).mul
    ((by decide : Odd (3:ℕ)).mul ov)
  by_cases phase : q%4=1
  · left
    refine ⟨g+1,v,?_,ov,?_⟩
    · rw [show 2^(g+1)*v=2*(2^g*v) by rw [pow_succ];ring,←rep]
      omega
    · simpa only [q,pow_succ,mul_assoc] using phase
  · right
    refine ⟨0,a,g,3*v,Or.inl rfl,by simp only [pow_zero,one_mul];omega,Nat.mul_pos (by decide) ov.pos,?_,?_⟩
    · rw [show 2^g*(3*v)=3*(2^g*v) by ring,←rep]
      omega
    · change q%4=3
      have := Nat.odd_iff.mp qodd
      omega

set_option maxHeartbeats 4000000 in
private theorem freeMixed {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (ht : Odd t) (admitted : (3+1024*t)%9=1)
    (short : ¬1099511627776∣1+81*t)
    (free : TriplingFreePhaseBase (1+108*t))
    (edge : (1+81*t)%1099511627776≠1099511627768)
    (below : TriplingAgreementBelowWith W P (3+1024*t)) :
    P (1+81*t) ↔ P (3*(1+81*t)-1) := by
  let B := 3+1024*t
  let K := 1+81*t
  let C := 1+108*t
  have tern : K%729=82 := by dsimp [K];clear * -admitted;omega
  have bin : K%2=0 := by obtain ⟨w,y⟩ := ht;dsimp [K];clear * -y;omega
  have ka : 3*C+1=4*K := by dsimp [K,C];clear * -t;omega
  have bottom := (extendedTriplingWeight_ge B).trans (hw.1 B)
  change ¬1099511627776∣K at short
  change TriplingFreePhaseBase C at free
  change K%1099511627776≠1099511627768 at edge
  have k0 : K%1099511627776≠0 := by clear * -short;omega
  have ck : P C ↔ P (9*C-1) := by
    obtain ⟨g,u,shape,odd,phase⟩ := free
    have eqn : 2^g*u=K := by clear * -shape ka;omega
    apply triplingAgreement_of_freePhase hp shape odd phase
    rw [eqn]
    have raw : extendedTriplingWeight K=K := by
      simp [extendedTriplingWeight,
        excludes (M:=8192) (b:=2031) bin (by decide) (by decide),
        excludes (M:=16) (b:=1) bin (by decide) (by decide),
        excludes (M:=4782969) (b:=1) tern (by decide) (by decide),
        excludes (M:=4782969) (b:=4782952) tern (by decide) (by decide),
        excludes (M:=1099511627776) (b:=1099511627759) bin (by decide) (by decide),
        edge,
        excludes (M:=1099511627776) (b:=1099511627775) bin (by decide) (by decide),
        k0]
    have fee := hw.2.2 K raw
      (Or.inl (by clear * -bin;omega)) (excludes (M:=262144) (b:=194543) bin (by decide) (by decide))
    apply below K (by dsimp [K];clear * -t;omega) (by clear * -tern;omega)
    exact fee.trans_lt ((show K<B by dsimp [K,B];clear * -t;omega).trans_le bottom)
  have h1 : shortcutStep^[2] C=K := by
    rw [show C=1+2^2*(27*t) by dsimp [C];ring]
    rw [shortcutIterate_add_pow,show shortcutStep^[2] 1=1 by decide,show shortcutSlope 2 1=3 by decide];dsimp [K];clear * -t;omega
  have h2 : shortcutStep^[2] (9*C-1)=3*K-1 := by
    rw [show 9*C-1=4*(3*K-1) by dsimp [K,C];clear * -t;omega];exact shortcutFork_halvings 2 _
  exact (label hp h1).symm.trans (ck.trans (label hp h2))

set_option maxHeartbeats 1800000 in
private theorem upperPaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (adm : (3+1024*t)%9=1) (paid : P (1+81*t) ↔ P 1)
    (below : TriplingAgreementBelowWith W P (3+1024*t)) :
    P (9*(3+1024*t)-1) ↔ P 1 := by
  have up := (TriplingTiedDepthZeroOddTail.orbits 3 (2*t) (by decide)).2.1
  change shortcutStep^[9] (9*(3+512*(2*t))-1)=3*(1+81*(2*t))-1 at up
  have base : 3+512*(2*t)=3+1024*t := by clear * - t; omega
  rw [base] at up
  apply (label hp up).trans
  by_cases neg : (2+512*t)%4782969=4782952
  · have donor := chargedHalfParent hp hw (3+1024*t) (2+512*t)
        (by clear * - t; omega) (by clear * - t; omega) neg below
    have lift := (TriplingTiedDepthZeroOddTail.orbits 4 t (by decide)).1
    change shortcutStep^[11] (3+2048*t)=1+243*t at lift
    have half : shortcutStep^[1] (3*(1+81*(2*t))-1)=1+243*t := by
      rw [show 3*(1+81*(2*t))-1=2*(1+243*t) by clear * - t; omega]
      exact shortcutFork_halvings 1 _
    rw [show 3+2048*t=2*(3+1024*t)-3 by clear * - t; omega] at lift
    exact (label hp half).trans ((label hp lift).symm.trans donor)
  · have cmp := TriplingTiedHalfParent.regular hp hw 3 (2*t) (by decide)
        (by change (3+512*(2*t))%9=1; rwa [base])
        (by change (2+256*(2*t))%4782969≠4782952; clear * - neg; omega)
        (by change TriplingAgreementBelowWith W P (3+512*(2*t)); rwa [base])
    change P ((1+81*(2*t))+1) ↔ P (3*(1+81*(2*t))-1) at cmp
    have half : shortcutStep^[1] ((1+81*(2*t))+1)=1+81*t := by
      rw [show (1+81*(2*t))+1=2*(1+81*t) by clear * - t; omega]
      exact shortcutFork_halvings 1 _
    exact cmp.symm.trans ((label hp half).trans paid)

set_option maxHeartbeats 3000000 in
private theorem agreementWithPaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (ht : Odd t) (admitted : (3+1024*t)%9=1)
    (short : ¬1099511627776∣1+81*t)
    (free : TriplingFreePhaseBase (1+108*t))
    (kp : P (1+81*t) ↔ P 1)
    (below : TriplingAgreementBelowWith W P (3+1024*t)) :
    P (3+1024*t) ↔ P (9*(3+1024*t)-1) := by
  let K := 1+81*t
  have pos := ht.pos
  have mix : P (3*K-1) ↔ P 1 := by
    by_cases edge : K%1099511627776=1099511627768
    · have hm := (Nat.mod_mod_of_dvd K (by decide : 16384∣1099511627776)).symm
      rw [edge] at hm
      have cut : 16384∣K+8 := by clear * -hm;omega
      have three : K%3=1 := by dsimp [K];clear * -t;omega
      have large : 7*K<3+1024*t := by dsimp [K];clear * -pos;omega
      have paid := (minusEightFundedPair hp hw three cut large below).2
      obtain ⟨_,_,turn⟩ := TriplingTiedDepthZeroOddTail.orbits 3 t (by decide)
      exact (label hp (h:=1) turn).symm.trans paid
    exact (freeMixed hp hw t ht admitted short free edge below).symm.trans kp
  obtain ⟨lo,_,_⟩ := TriplingTiedDepthZeroOddTail.orbits 3 (2*t) (by decide)
  change shortcutStep^[9] (3+512*(2*t))=1+81*(2*t) at lo
  rw [show 3+512*(2*t)=3+1024*t by ring] at lo
  have step : shortcutStep (1+81*(2*t))=3*K-1 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];clear * -t;omega)];dsimp [K];clear * -t;omega
  exact (label hp lo).trans ((label hp (h:=1) step).trans
    (mix.trans (upperPaid hp hw t admitted kp below).symm))

/-- The upper arm reaches a funded label at every admitted width-ten parent. -/
theorem upper_paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (ht : Odd t) (admitted : (3+1024*t)%9=1)
    (below : TriplingAgreementBelowWith W P (3+1024*t)) :
    P (9*(3+1024*t)-1) ↔ P 1 :=
  upperPaid hp hw t admitted (TriplingTiedWidthTenPure.purePaid hp hw t ht admitted below) below

/-- Agreement holds outside the deep zero cofactor on the free phase of the smaller gate. -/
theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (ht : Odd t) (admitted : (3+1024*t)%9=1)
    (outside : ¬(2^40 ∣ 1+81*t ∧ TriplingFreePhaseBase (1+108*t)))
    (below : TriplingAgreementBelowWith W P (3+1024*t)) :
    P (3+1024*t) ↔ P (9*(3+1024*t)-1) := by
  rcases freeOrShortPhase t ht with free | covered
  · exact agreementWithPaid hp hw t ht admitted (fun deep => outside ⟨deep,free⟩) free
      (TriplingTiedWidthTenPure.purePaid hp hw t ht admitted below) below
  · exact triplingAgreement_of_resonantShortPhaseCovered hp covered

#print axioms upper_paid
#print axioms agreement

end CollatzConjecture.TriplingTiedWidthTen

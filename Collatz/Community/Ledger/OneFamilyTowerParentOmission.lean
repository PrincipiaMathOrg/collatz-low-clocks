import Collatz.Community.Ledger.OneFamilyTowerRequestChunksB
import Collatz.Community.Ledger.OneFamilySourceDescentBypass
import Collatz.Community.Ledger.OneFamilyTowerSourceContacts

/-! Omit the complete three-source tower parent progression from Sparse support.
`tower_request_cases` classifies every canonical request meeting the broad parent ray
15485914+31850496n; `tower_parent_omitted` removes the finer parent AP from
`OneFamilySourceDescentBypass.Support` using each ray's own source and the earlier
retained contacts of `OneFamilyTowerSourceContacts.three_source_contacts`. -/
namespace CollatzConjecture.OneFamilyTowerParentOmission
open TriplingOneFamilySparseRequests
open Function

theorem tower_request_cases {q : RequestRay}
    (member : q∈TriplingMersenneSupport.paperRequests) (t n : ℕ)
    (contact : parent q t=15485914+31850496*n) :
    q=⟨615,576,154,144⟩ ∨ q=⟨507903,497664,150490,147456⟩ ∨ q=⟨561151,497664,1330138,1179648⟩ := by
  have ok := OneFamilyTowerRequestChunksB.classify q member
  change (decide (q=OneFamilyTowerRequestChunksA.ray0 ∨ q=OneFamilyTowerRequestChunksA.ray1 ∨
    q=OneFamilyTowerRequestChunksA.ray2) || OneFamilyTowerRequestChunksA.miss q)=true at ok
  rw [Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with h | h
  · exact h
  · exact (OneFamilyTowerRequestChunksA.miss_sound q h t n contact).elim

theorem tower_parent_omitted (j : ℕ) :
    ¬OneFamilySourceDescentBypass.Support (25811299755668691458042759327552573193341914+58120796666991446582656975584513214749474816*j) := by
  rintro ⟨q,mem,t,_,contact,_,_,_,_,_,_,_,_,descent⟩
  have broad : parent q t=15485914+31850496*(810389255968531587641296365606129750+1824800363140073127359051977856583921*j) := by
    rw [contact]; omega
  obtain ⟨⟨w0,p0,l0,u0,e0⟩,⟨w1,p1,l1,u1,e1⟩,⟨w2,p2,l2,u2,e2⟩⟩ :=
    OneFamilyTowerSourceContacts.three_source_contacts j
  rcases tower_request_cases mem t _ broad with h | h | h
  · subst h
    have c : 154+144*t=25811299755668691458042759327552573193341914+58120796666991446582656975584513214749474816*j := contact
    have src : source ⟨615,576,154,144⟩ t=4*(10+144*(179245137192143690680852495330226202731541+403616643520773934601784552670230657982464*j))-1 := by
      change 615+576*t=_
      omega
    apply descent
    rw [src]
    exact ⟨w0,1,42,p0,l0,Or.inr (Or.inl u0),by rw [Function.iterate_one]; exact e0.symm⟩
  · subst h
    have c : 150490+147456*t=25811299755668691458042759327552573193341914+58120796666991446582656975584513214749474816*j := contact
    have src : source ⟨507903,497664,150490,147456⟩ t=2*(17+243*(179245137192143690680852495330226202731541+403616643520773934601784552670230657982464*j))-1 := by
      change 507903+497664*t=_
      omega
    apply descent
    rw [src]
    exact ⟨w1,1,132,p1,l1,Or.inr (Or.inl u1),by rw [Function.iterate_one]; exact e1.symm⟩
  · subst h
    have c : 1330138+1179648*t=25811299755668691458042759327552573193341914+58120796666991446582656975584513214749474816*j := contact
    have src : source ⟨561151,497664,1330138,1179648⟩ t=(17+243*(179245137192143690680852495330226202731541+403616643520773934601784552670230657982464*j))/4-1 := by
      change 561151+497664*t=_
      omega
    apply descent
    rw [src]
    exact ⟨w2,1,26,p2,l2,Or.inr (Or.inl u2),by rw [Function.iterate_one]; exact e2.symm⟩

#print axioms tower_request_cases
#print axioms tower_parent_omitted
end CollatzConjecture.OneFamilyTowerParentOmission

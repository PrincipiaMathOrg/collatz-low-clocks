import Collatz.Community.Ledger.OneFamilyOwnerAnchor

namespace CollatzConjecture.OneFamilyOwnerEightyFiveDonor
open Function OneFamilyOwnerAnchor
open private run transport from Collatz.Community.Ledger.OneFamilyThirdOrdinarySources
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000

abbrev donor (t : ℕ) := 8670419699404475302601259+12922163778453346597864482*t

/-- Both original starts meet the donor one ordinary step after it starts. -/
theorem donor_data (t : ℕ) :
    shortcutStep^[61] (owner (85+128*t))=shortcutStep (donor t) ∧
    shortcutStep^[69] (rowStart (85+128*t))=shortcutStep (donor t) ∧
    0<donor t ∧ donor t%18=3 ∧ ¬Omitted (donor t) ∧
    donor t<(3*owner (85+128*t)+1)/2 ∧ donor t<(3*rowStart (85+128*t)+1)/2 := by
  let b := 13005629549106712953901889
  let s := 19383245667680019896796723
  have dv : shortcutStep (donor t)=b+s*t :=
    run 1 8670419699404475302601259 12922163778453346597864482 b s t
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hn : owner (85+128*t)=7400007857731513546019487+11028775631935812547903488*t := by
    dsimp [owner]; ring
  have hy : rowStart (85+128*t)=7795893051766532789222175+11618792435290403342647296*t := by
    dsimp [rowStart]; ring
  rw [hn,hy]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (run 61 7400007857731513546019487 11028775631935812547903488 b s t
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans dv.symm
  · exact (run 69 7795893051766532789222175 11618792435290403342647296 b s t
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans dv.symm
  all_goals clear dv hn hy b s
  · dsimp [donor]; omega
  · rw [show donor t=3+18*(481689983300248627922292+717897987691852588770249*t) by dsimp [donor,owner,rowStart]; ring,Nat.add_mul_mod_self_left] <;> decide
  · rintro ⟨j,h|h⟩
    · have e := congrArg (fun n : ℕ => n%243) h
      change donor t%243=owner j%243 at e
      rw [show donor t=111+243*(35680739503722120586836+53177628717915006575574*t) by dsimp [donor,owner,rowStart]; ring, show owner j=30+243*(313627735181637966779+354577405862133891072*j) by dsimp [donor,owner,rowStart]; ring, Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at e
      exact (by decide : ¬(111%243=30%243)) e
    · have e := congrArg (fun n : ℕ => n%243) h
      change donor t%243=rowStart j%243 at e
      rw [show donor t=111+243*(35680739503722120586836+53177628717915006575574*t) by dsimp [donor,owner,rowStart]; ring, show rowStart j=99+243*(330406173689297611092+373546567492618420224*j) by dsimp [donor,owner,rowStart]; ring, Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at e
      exact (by decide : ¬(111%243=99%243)) e
  all_goals dsimp [donor]; omega

/-- Thirteen cofactor residues have an ordinary unit return below both original buyers. -/
theorem smaller_unit (t : ℕ) (e₂ : t%16≠2) (e₁₀ : t%16≠10) (e₁₄ : t%16≠14) :
    ∃ k u : ℕ, (k=2 ∨ k=3 ∨ k=5) ∧ shortcutStep^[k] (donor t)=u ∧
      0<u ∧ u%3≠0 ∧ u<(3*owner (85+128*t)+1)/2 ∧ u<(3*rowStart (85+128*t)+1)/2 := by
  have table : ∀ r : Fin 16, r.val=2 ∨ r.val=10 ∨ r.val=14 ∨
      r.val%2=1 ∨ r.val%4=0 ∨ r.val=6 := by decide +kernel
  have tr := table ⟨t%16, Nat.mod_lt _ (by decide)⟩
  change t%16=2 ∨ t%16=10 ∨ t%16=14 ∨ (t%16)%2=1 ∨ (t%16)%4=0 ∨ t%16=6 at tr
  have rest := ((tr.resolve_left e₂).resolve_left e₁₀).resolve_left e₁₄
  clear tr e₂ e₁₀ e₁₄ table
  have h₂ : (t%16)%2=t%2 := Nat.mod_mod_of_dvd _ (by decide)
  have h₄ : (t%16)%4=t%4 := Nat.mod_mod_of_dvd _ (by decide)
  rw [h₂,h₄] at rest
  clear h₂ h₄
  rcases rest with h|h|h
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, t=1+2*j := ⟨t/2,by omega⟩
    clear h
    have eqn : donor (1+2*j)=21592583477857821900465741+25844327556906693195728964*j := by dsimp [donor]; ring
    refine ⟨2,16194437608393366425349306+19383245667680019896796723*j,Or.inl rfl,?_,by omega,?_,?_,?_⟩
    · rw [eqn]
      exact run 2 21592583477857821900465741 25844327556906693195728964 16194437608393366425349306 19383245667680019896796723 j (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 16194437608393366425349306+19383245667680019896796723*j=1+3*(5398145869464455475116435+6461081889226673298932241*j) by ring, Nat.add_mul_mod_self_left] <;> decide
    all_goals clear eqn; dsimp [owner,rowStart]; omega
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, t=4*j := ⟨t/4,by omega⟩
    clear h
    have eqn : donor (4*j)=8670419699404475302601259+51688655113813386391457928*j := by dsimp [donor]; ring
    refine ⟨3,9754222161830034715426417+58149737003040059690390169*j,Or.inr (Or.inl rfl),?_,by omega,?_,?_,?_⟩
    · rw [eqn]
      exact run 3 8670419699404475302601259 51688655113813386391457928 9754222161830034715426417 58149737003040059690390169 j (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 9754222161830034715426417+58149737003040059690390169*j=1+3*(3251407387276678238475472+19383245667680019896796723*j) by ring, Nat.add_mul_mod_self_left] <;> decide
    all_goals clear eqn; dsimp [owner,rowStart]; omega
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, t=6+16*j := ⟨t/16,by omega⟩
    clear h
    have eqn : donor (6+16*j)=86203402370124554889788151+206754620455253545565831712*j := by dsimp [donor]; ring
    refine ⟨5,72734120749792593188258753+174449211009120179071170507*j,Or.inr (Or.inr rfl),?_,by omega,?_,?_,?_⟩
    · rw [eqn]
      exact run 5 86203402370124554889788151 206754620455253545565831712 72734120749792593188258753 174449211009120179071170507 j (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [show 72734120749792593188258753+174449211009120179071170507*j=2+3*(24244706916597531062752917+58149737003040059690390169*j) by ring, Nat.add_mul_mod_self_left] <;> decide
    all_goals clear eqn; dsimp [owner,rowStart]; omega

/-- On the other three residues, the caller may supply retention of this same donor. -/
theorem recover {P K : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t x : ℕ)
    (hx : x=owner (85+128*t) ∨ x=rowStart (85+128*t))
    (retained : (t%16=2 ∨ t%16=10 ∨ t%16=14) → K (donor t))
    (ih : ∀ u, 0<u → u<(3*x+1)/2 → (u%3≠0 ∨ K u) → ¬Omitted u → (P u ↔ P 1)) :
    P x ↔ P 1 := by
  obtain ⟨hn,hy,pos,_,normal,pn,py⟩ := donor_data t
  have label : P x ↔ P (donor t) := by
    rcases hx with rfl|rfl
    · have h := transport hp 61 (owner (85+128*t))
      rw [hn] at h
      exact h.trans (hp _).symm
    · have h := transport hp 69 (rowStart (85+128*t))
      rw [hy] at h
      exact h.trans (hp _).symm
  by_cases hard : t%16=2 ∨ t%16=10 ∨ t%16=14
  · have cost : donor t<(3*x+1)/2 := by
      rcases hx with rfl|rfl
      · exact pn
      · exact py
    exact label.trans (ih _ pos cost (Or.inr (retained hard)) normal)
  · obtain ⟨k,u,_,eqn,pu,unit,bu,byr⟩ := smaller_unit t
      (fun h => hard (Or.inl h)) (fun h => hard (Or.inr (Or.inl h)))
      (fun h => hard (Or.inr (Or.inr h)))
    have h := transport hp k (donor t)
    rw [eqn] at h
    have cost : u<(3*x+1)/2 := by
      rcases hx with rfl|rfl
      · exact bu
      · exact byr
    exact label.trans (h.trans (ih _ pu cost (Or.inl unit) (unit_outside unit)))

#print axioms donor_data
#print axioms smaller_unit
#print axioms recover
end CollatzConjecture.OneFamilyOwnerEightyFiveDonor

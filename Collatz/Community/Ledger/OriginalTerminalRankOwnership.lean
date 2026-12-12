import Collatz.Community.Ledger.OriginalTerminalRankOwnershipTable
import Collatz.Community.Ledger.LeastLiveSourceRank

/-! # Least-source rank on the terminal comparison and its predecessor chains

The terminal pair of progressions and the 290 and 312 predecessors
have only one incident request row. The 328 progression has two actual
incident rows. The second has a strictly larger source, so survival
of row zero there fixes both the value and the owner of the minimum.
-/
namespace CollatzConjecture.OriginalTerminalRankOwnership

open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus LeastLiveSourceRank

def Class (P : ℕ) : Prop := P ≡ 22149946 [MOD modulus] ∨ P ≡ 102771514 [MOD modulus]
def Interior (P : ℕ) : Prop := P ≡ 106163002 [MOD modulus] ∨ P ≡ 91159354 [MOD modulus]
def Mixed (P : ℕ) : Prop := P ≡ 12086074 [MOD modulus]

theorem of_coordinates {P : ℕ}
    (binary : P ≡ 15162 [MOD 16384] ∨ P ≡ 11066 [MOD 16384])
    (ternary : P ≡ 10 [MOD 6561]) : Class P := by
  have join (a : ℕ) (x : P ≡ a [MOD 16384]) (y : P ≡ a [MOD 6561]) : P ≡ a [MOD modulus] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (16384:ℕ).Coprime 6561)).mp ⟨x,y⟩
  rcases binary with b | b
  · exact Or.inl (join _ (b.trans (by decide +kernel : 15162 ≡ 22149946 [MOD 16384]))
      (ternary.trans (by decide +kernel : 10 ≡ 22149946 [MOD 6561])))
  · exact Or.inr (join _ (b.trans (by decide +kernel : 11066 ≡ 102771514 [MOD 16384]))
      (ternary.trans (by decide +kernel : 10 ≡ 102771514 [MOD 6561])))

/-- A parent on a ray retains its base modulo the gcd of the two periods. -/
private theorem coordinate {r : RequestRay} {v a : ℕ} (near : parent r v ≡ a [MOD modulus]) :
    r.parentBase%(r.parentStride.gcd modulus)=a%(r.parentStride.gcd modulus) := by
  let g:=r.parentStride.gcd modulus
  have reduced:=near.of_dvd (Nat.gcd_dvd_right r.parentStride modulus)
  change (r.parentBase+r.parentStride*v)%g=a%g at reduced
  obtain ⟨h,eqn⟩:=Nat.gcd_dvd_left r.parentStride modulus
  change r.parentStride=g*h at eqn
  rwa [eqn,Nat.mul_assoc,Nat.add_mul_mod_self_left] at reduced

private theorem incident_unique {r : RequestRay} {v : ℕ} (mem : r∈paperRequests)
    (near : Class (parent r v) ∨ Interior (parent r v)) : r=zeroRay := by
  have ok := check_ray mem
  rcases ok with own|⟨h₁,h₂,h₃,h₄,_⟩
  · exact own
  rcases near with (q|q)|(q|q)
  · exact (h₁ (coordinate q)).elim
  · exact (h₂ (coordinate q)).elim
  · exact (h₃ (coordinate q)).elim
  · exact (h₄ (coordinate q)).elim

theorem incident_only_zero {r : RequestRay} {v : ℕ} (mem : r∈paperRequests)
    (near : Class (parent r v)) : r=zeroRay := incident_unique mem (Or.inl near)

theorem interior_incident_only_zero {r : RequestRay} {v : ℕ} (mem : r∈paperRequests)
    (near : Interior (parent r v)) : r=zeroRay := incident_unique mem (Or.inr near)

theorem mixed_incident {r : RequestRay} {v : ℕ} (mem : r∈paperRequests)
    (near : Mixed (parent r v)) : r=zeroRay ∨ r=otherRay := by
  have ok := check_ray mem
  rcases ok with own|⟨_,_,_,_,extra⟩
  · exact Or.inl own
  exact Or.inr (extra.resolve_left (not_not.mpr (coordinate near)))

theorem row_zero_source (v : ℕ) : source zeroRay v=4*parent zeroRay v-1 := by
  change 615+576*v=4*(154+144*v)-1
  omega

theorem other_source_surplus (v : ℕ) :
    source otherRay v=(4*parent otherRay v-1)+(88008+77760*v) := by
  change 563247+497664*v=(4*(118810+104976*v)-1)+(88008+77760*v)
  omega

/-- Every source from row 5264 is strictly more expensive than the row-zero
source for the same parent. -/
theorem other_source_above (v : ℕ) : 4*parent otherRay v-1<source otherRay v := by
  rw [other_source_surplus]
  exact Nat.lt_add_of_pos_right (by omega)

theorem zero_mem : zeroRay∈paperRequests := by
  rw [original_numeric_rows]
  exact List.mem_append_left _ (by decide +kernel : zeroRay∈initialRequests)

/-- Literal membership of the exceptional row in the packed paper list. -/
theorem other_mem : otherRay∈paperRequests := by
  let c := numericGroup05[2]'(by decide +kernel)
  have hrow : otherRay∈certifiedReader c.count c.start c.bits := by decide +kernel
  rw [original_numeric_rows]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨c,List.mem_flatten.mpr ⟨numericGroup05,?_,?_⟩,hrow⟩
  · exact List.mem_iff_getElem.mpr ⟨5,by decide +kernel,rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨2,by decide +kernel,rfl⟩

private theorem parameters {P : ℕ} (near : Mixed P) :
    parent zeroRay (83930+746496*(P/modulus))=P ∧
    parent otherRay (114+1024*(P/modulus))=P := by
  have eqn:=Nat.mod_add_div P modulus
  have remn : P%modulus=12086074 := near
  rw [remn] at eqn
  clear near remn
  change 12086074+107495424*(P/107495424)=P at eqn
  change 154+144*(83930+746496*(P/107495424))=P ∧
    118810+104976*(114+1024*(P/107495424))=P
  omega

/-- Both listed rows actually occur at every parent in the mixed class. -/
theorem mixed_incident_iff {P : ℕ} {r : RequestRay} (near : Mixed P) :
    (r∈paperRequests ∧ ∃ v, parent r v=P) ↔ r=zeroRay ∨ r=otherRay := by
  refine ⟨fun ⟨mem,v,eqn⟩=>mixed_incident mem (eqn.symm ▸ near),?_⟩
  rintro (rfl|rfl)
  · exact ⟨zero_mem,_,(parameters near).1⟩
  · exact ⟨other_mem,_,(parameters near).2⟩

private theorem unique_live_source {fuel : ℕ→ℕ} {P x : ℕ} (near : Class P ∨ Interior P)
    (live : LiveFor fuel paperRequests P x) : x=4*P-1 := by
  obtain ⟨r,mem,v,src,par,_⟩:=live
  obtain rfl:=incident_unique mem (par.symm ▸ near)
  exact src.symm.trans ((row_zero_source v).trans (congrArg (fun t:ℕ=>4*t-1) par))

private theorem unique_tau {fuel : ℕ→ℕ} {P : ℕ} (near : Class P ∨ Interior P)
    (s : sparse fuel paperRequests P=true) : tau fuel paperRequests P=4*P-1 := by
  obtain ⟨r,mem,v,_,par,_,live⟩:=sparse_iff.mp s
  exact unique_live_source near (tau_spec ⟨_,r,mem,v,rfl,par,live⟩)

/-- Both terminal populations have the same least-source rank formula. -/
theorem tau_eq {P : ℕ} (near : Class P) (s : S P) : tau Nat.size paperRequests P=4*P-1 :=
  unique_tau (Or.inl near) s

/-- The same formula holds throughout both unique-owner predecessor classes. -/
theorem interior_tau_eq {P : ℕ} (near : Interior P) (s : S P) : tau Nat.size paperRequests P=4*P-1 :=
  unique_tau (Or.inr near) s

theorem mixed_live_lower {fuel : ℕ→ℕ} {P x : ℕ} (near : Mixed P)
    (live : LiveFor fuel paperRequests P x) : 4*P-1≤x := by
  obtain ⟨r,mem,v,src,par,_⟩:=live
  rcases mixed_incident mem (par.symm ▸ near) with rfl|rfl
  · rw [←src,←par,row_zero_source]
  · rw [←src,←par]
    exact (other_source_above v).le

/-- Only the smaller of the two actual source rows can attain the cutoff
when the row-zero source is live. -/
theorem mixed_tau_of_live {fuel : ℕ→ℕ} {P : ℕ} (near : Mixed P)
    (live : LiveFor fuel paperRequests P (4*P-1)) : tau fuel paperRequests P=4*P-1 :=
  Nat.le_antisymm (Nat.sInf_le live) (mixed_live_lower near (tau_spec ⟨_,live⟩))

theorem mixed_tau_eq {P : ℕ} (near : Mixed P)
    (live : drops (4*P-1) (4*P-1).size (4*P-1)=false) : tau Nat.size paperRequests P=4*P-1 := by
  obtain ⟨par,_⟩:=parameters near
  have src:=(row_zero_source _).trans (congrArg (fun t:ℕ=>4*t-1) par)
  apply mixed_tau_of_live near
  exact ⟨zeroRay,zero_mem,_,src,par,by rw [src]; exact live⟩

theorem mixed_minimizer {P v : ℕ} {r : RequestRay} (near : Mixed P)
    (live : drops (4*P-1) (4*P-1).size (4*P-1)=false)
    (mem : r∈paperRequests) (par : parent r v=P)
    (at_min : source r v=tau Nat.size paperRequests P) : r=zeroRay := by
  rcases mixed_incident mem (par.symm ▸ near) with own|rfl
  · exact own
  · have strict:=other_source_above v
    rw [par,at_min,mixed_tau_eq near live] at strict
    exact strict.false.elim

#print axioms tau_eq
#print axioms interior_tau_eq
#print axioms mixed_incident_iff
#print axioms mixed_tau_eq
#print axioms mixed_minimizer
end CollatzConjecture.OriginalTerminalRankOwnership

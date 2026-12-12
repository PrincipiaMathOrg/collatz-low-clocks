import Collatz.Community.Ledger.OneFamilyRow166SourceBypass

/-! # Row-166 window strictness at r = 294 (part lean-7ce06f092be1)

The parent `c = 203230772397701402472874 + 229766158998662761414656*m` at the window parameter
`m = 195830983421 + 247669456896*294 = 73010651310845` (so `c = 16775376917683741265053439274397217194`)

* `old_support`: lies in `OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows` (S0), through the retained
  paper request whose source is `SparseOwnerReturns.source m`, with every earlier guard checked: the source is
  live and Keep (its row-166 start is live), not on the `2^60` offset, `m` is not Covered and is `53135` mod
  `3^10`, the row-three visitor `j = 1236441790` is not live, `j` is not `1208` mod `2187`, and `j` avoids all
  120 visitor-row phases.
* `not_new_support`: does not lie in `OneFamilyRow166SourceBypass.SStarAvoidRow166` (S1): the incoming
  requests are only `q0`, `q254`, `q11400` (`all_requests`, otherwise `miss_sound`), and the `q254` source is
  the window owner source at `r = 294` (the `owner_parent_omitted` template).
* `strict`: `S1 ⊆ S0` and `S0 \ S1` contains `c`.
* `forwardPaid`: `c` is ForwardPaid (`T^32 c` and `T^170 (9c-1)` are at most `c/196609`); reported apart from
  strictness: this witness is a paid parent, so the cut is strict on the parent set but this witness is not an
  unpaid gate.
-/

namespace CollatzConjecture.OneFamilyRow166WindowStrict
open OneFamilyRetainedSource TriplingOneFamilySparseRequests
open private retainedRequest request_member from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
open private A S q0 q254 q11400 all_requests from
  Collatz.Community.Ledger.OneFamilyOffsetPhaseFourParentOmission
open private predecessor_contact0 predecessor_contact254 predecessor_contact11400 from
  Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private miss_sound from Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission
open private not_covered from Collatz.Community.Ledger.OneFamilyRow166WindowReturn
set_option maxRecDepth 150000
set_option maxHeartbeats 8000000

/-- The witness parent, at window parameter `r = 294`. -/
def witness : ℕ :=
  203230772397701402472874+229766158998662761414656*(195830983421+247669456896*294)

theorem witness_eq : witness = 16775376917683741265053439274397217194 := by
  unfold witness; norm_num

private theorem m_eq : (195830983421+247669456896*294 : ℕ) = 53135+59049*1236441790 := by norm_num

private theorem size_eq {n K : ℕ} (lo : 2^(K-1) ≤ n) (hi : n < 2^K) (pos : 0 < K) : Nat.size n = K := by
  apply le_antisymm (Nat.size_le.mpr hi)
  have := Nat.lt_size.mpr lo
  omega

private theorem source_live : live (SparseOwnerReturns.source (53135+59049*1236441790)) := by
  have e : SparseOwnerReturns.source (53135+59049*1236441790) =
      6290766344131402974395039727898956447 := by unfold SparseOwnerReturns.source; norm_num
  rw [e]
  unfold live
  rw [size_eq (K:=123) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

private theorem row166_live : live (OneFamilyOwnerKeepSource.row166Start (53135+59049*1236441790)) := by
  have e : OneFamilyOwnerKeepSource.row166Start (53135+59049*1236441790) =
      6627309399578761981255679713342110495 := by unfold OneFamilyOwnerKeepSource.row166Start; norm_num
  rw [e]
  unfold live
  rw [size_eq (K:=123) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

private theorem visitor_dead :
    ¬ live (6867465800156068235158248431+7631697331525521036810387456*1236441790) := by
  have e : 6867465800156068235158248431+7631697331525521036810387456*1236441790 =
      9436149516197104461592559591848434671 := by norm_num
  rw [e]
  unfold live
  rw [size_eq (K:=123) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

private theorem phases_avoid :
    OneFamilyVisitorRowSourceBypass.phases.all (fun p => decide (1236441790 % p.2 ≠ p.1 % p.2)) = true := by
  decide +kernel

/-- Membership in S0 from the guards at a row-three visitor index `j` (`m = 53135 + 59049 j`). -/
private theorem old_of (j : ℕ)
    (cov : ¬ SparseOwnerReturns.Covered (53135+59049*j))
    (alive : live (SparseOwnerReturns.source (53135+59049*j)))
    (keep : Keep (SparseOwnerReturns.source (53135+59049*j)))
    (vdead : ¬ live (6867465800156068235158248431+7631697331525521036810387456*j))
    (dbl : j % 2187 ≠ 1208)
    (rows : ∀ p ∈ OneFamilyVisitorRowSourceBypass.phases, j % p.2 ≠ p.1 % p.2) :
    OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows
      (203230772397701402472874+229766158998662761414656*(53135+59049*j)) := by
  have src : source retainedRequest (459415627707477489+519400496868360192*(53135+59049*j)) =
      SparseOwnerReturns.source (53135+59049*j) := by
    dsimp [source,retainedRequest,SparseOwnerReturns.source]; ring
  have par : parent retainedRequest (459415627707477489+519400496868360192*(53135+59049*j)) =
      203230772397701402472874+229766158998662761414656*(53135+59049*j) := by
    dsimp [parent,retainedRequest]; ring
  refine ⟨retainedRequest,request_member,459415627707477489+519400496868360192*(53135+59049*j),
    by decide,par,by omega,src ▸ alive,src ▸ keep,?_,?_,?_,?_,?_⟩
  · rintro ⟨i,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    omega
  · rintro ⟨i,hit,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    have same : i=53135+59049*j := by omega
    subst same
    rcases hit with h|h|h|h|h
    · exact cov h
    all_goals omega
  · rintro ⟨i,oldLive,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    have same : i=j := by omega
    subst same
    exact vdead oldLive
  · rintro ⟨r,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    omega
  · rintro ⟨a,s,k,mem,eq⟩
    rw [src] at eq
    unfold SparseOwnerReturns.source at eq
    have hj : j = a+s*k := by
      generalize s*k = z at eq ⊢
      omega
    exact rows (a,s) mem (by rw [hj, Nat.add_mul_mod_self_left])

/-- The witness lies in the old support S0. -/
theorem old_support : OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows witness := by
  unfold witness
  rw [m_eq]
  have cov := not_covered 294
  rw [m_eq] at cov
  refine old_of 1236441790 cov source_live
    ((OneFamilyOwnerKeepTwoStarts.keep_iff_row166 _).mpr row166_live) visitor_dead (by norm_num) ?_
  intro p mem
  have := List.all_eq_true.mp phases_avoid p mem
  simpa using this

/-- The witness is not in the new support S1: every incoming request is excluded. -/
theorem not_new_support : ¬ OneFamilyRow166SourceBypass.SStarAvoidRow166 witness := by
  let m := 195830983421+247669456896*294
  rintro ⟨q,mem,t,_,contact,_,alive,_,offset,_,_,_,_,excluded⟩
  have hit : parent q t=A+S*m := contact
  rcases all_requests q mem with h | h | h | h
  · subst q
    have drops := predecessor_contact0 t m hit
    unfold OneFamilyRetainedSource.live at alive
    rw [drops] at alive
    contradiction
  · subst q
    exact excluded ⟨294,predecessor_contact254 t m hit⟩
  · subst q
    exact offset ⟨214+243*m,predecessor_contact11400 t m hit⟩
  · exact miss_sound A S q h t m hit

/-- S1 is a proper subset of S0. -/
theorem strict :
    (∀ c, OneFamilyRow166SourceBypass.SStarAvoidRow166 c →
      OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows c) ∧
    ∃ c, OneFamilyVisitorRowSourceBypass.SStarAvoidVisitorRows c ∧
      ¬ OneFamilyRow166SourceBypass.SStarAvoidRow166 c :=
  ⟨OneFamilyRow166SourceBypass.subsupport, witness, old_support, not_new_support⟩

/-- Reported separately: the witness is ForwardPaid (clocks 32 and 170). -/
theorem forwardPaid : ForwardPaid witness := by
  rw [witness_eq]
  refine ⟨32,170,?_,?_,?_,?_⟩ <;> decide +kernel

#print axioms old_support
#print axioms not_new_support
#print axioms strict
#print axioms forwardPaid
end CollatzConjecture.OneFamilyRow166WindowStrict

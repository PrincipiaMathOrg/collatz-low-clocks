import Collatz.Community.Ledger.OriginalSparseSourceWallet
import Collatz.Community.Ledger.OriginalSparseRow18717Clocks

/-! The 64-stride extension at the literal sparse rank, from findings
n-b4c816e01e. The only inputs to the exported cofinal interval are the
global sharp price bound and the off-sharp price bound for the canonical
paper request list. The row occurrence and its 25-step receipt are checked
here using the accepted decoder and ordinary shortcut transport. -/

namespace CollatzConjecture.OriginalSparseRow18717Extension

open Function FullHorizonOccupancy
open TriplingOneFamilySparseRequests OriginalSparseSourceWallet OneFamilyChainEndToEnd
open TriplingMersenneSupport (paperRequests)
open OriginalSparseFirstFailure (Sparse)
open OriginalSparseRow18717Clocks

def firstRay : RequestRay := ⟨113994523, 107495424, 22412235390346, 21134460321792⟩
def secondRay : RequestRay := ⟨1661904667, 1289945088, 326743752981898, 253613523861504⟩
def endpoint (u : ℕ) : ℕ := src u + 6879707135

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem firstRay_mem : firstRay ∈ paperRequests := by
  have hc : 292 < TriplingMersenneSupport.chunks.length := by decide +kernel
  have found :
      (OneFamilyPaperRequestBounds.decodeChunk (TriplingMersenneSupport.chunks[292]!))[27]? =
          some firstRay := by decide +kernel
  have chunk_mem : TriplingMersenneSupport.chunks[292]! ∈ TriplingMersenneSupport.chunks := by
    rw [getElem!_pos TriplingMersenneSupport.chunks 292 hc]
    exact List.mem_iff_getElem.mpr ⟨292, hc, rfl⟩
  change firstRay ∈ TriplingMersenneSupport.initialRequests ++
    TriplingMersenneSupport.chunks.flatMap OneFamilyPaperRequestBounds.decodeChunk
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, chunk_mem, List.mem_of_getElem? found⟩)

private theorem chart_predecessor (u : ℕ) :
    ∃ y j, 0 < y ∧ y < src u ∧ shortcutStep^[j] y = src u := by
  let base : ℕ := 8791883348770629106011014818815
  let stride : ℕ := 10141204801825835211973625643008
  have pBase : 0 < base := by decide
  have lBase : base < sourceBase := by decide
  have lStride : stride ≤ sourceStride := by decide
  refine ⟨base+stride*u, 25, pBase.trans_le (Nat.le_add_right _ _), ?_, ?_⟩
  · exact add_lt_add_of_lt_of_le lBase (Nat.mul_le_mul_right u lStride)
  · have eq : base+stride*u = base+2^25*(2^78*u) := by
      rw [show stride = 2^25*2^78 by decide, Nat.mul_assoc]
    rw [eq, shortcutIterate_add_pow]
    rw [show shortcutStep^[25] base = sourceBase by decide +kernel,
      show shortcutSlope 25 base = 3^16 by decide +kernel]
    unfold src
    rw [← Nat.mul_assoc, show 3^16*2^78 = sourceStride by decide]


private theorem source_floor (u : ℕ) : sourceBase ≤ src u := by
  exact Nat.le_add_right _ _

private theorem native_size {m : ℕ} (hm : 0 < m) : Nat.size m = m.log2+1 := by
  apply Nat.le_antisymm
  · exact Nat.size_le.mpr ((Nat.log2_lt hm.ne').mp (Nat.lt_succ_self _))
  · apply Nat.succ_le_of_lt
    apply Nat.lt_size.mpr
    by_contra! h
    exact (Nat.lt_irrefl _) ((Nat.log2_lt hm.ne').mpr h)

private theorem cofactor_mod12 (u : ℕ) : cofactor u % 12 = 6 := by
  have h : cofactor u ≡ cofactorBase [MOD cofactorPeriod] :=
    Nat.add_modulus_mul_modEq_iff.mpr .rfl
  have h' : (cofactor u) % 12 = cofactorBase % 12 :=
    Nat.ModEq.of_dvd (by decide) h
  exact h'.trans (by decide)

private theorem first_offsets {u v : ℕ}
    (low : src u < source firstRay v) (high : source firstRay v ≤ endpoint u) :
    ∃ i : Fin 68, source firstRay v = src u + delta i.val := by
  have eq := src_eq u
  change src u < 113994523+107495424*v at low
  change 113994523+107495424*v ≤ src u+6879707135 at high
  have hv : cofactor u < v := by omega
  have span : v - cofactor u - 1 < 63 := by omega
  let i : Fin 68 := ⟨v-cofactor u-1, by omega⟩
  refine ⟨i, ?_⟩
  change 113994523+107495424*v = src u+delta (v-cofactor u-1)
  rw [delta, ite_eq_left span]
  omega

private theorem second_offsets {u v : ℕ}
    (low : src u < source secondRay v) (high : source secondRay v ≤ endpoint u) :
    ∃ i : Fin 68, source secondRay v = src u + delta i.val := by
  have eq := src_eq u
  have ht : cofactor u = 6 + 12*(cofactor u/12) := by
    have h := (Nat.mod_add_div (cofactor u) 12).symm
    rwa [cofactor_mod12] at h
  change src u < 1661904667+1289945088*v at low
  change 1661904667+1289945088*v ≤ src u+6879707135 at high
  have hv : cofactor u/12 ≤ v := by omega
  have span : 63 + (v-cofactor u/12) < 68 := by omega
  let i : Fin 68 := ⟨63+(v-cofactor u/12), span⟩
  refine ⟨i, ?_⟩
  change 1661904667+1289945088*v = src u+delta (63+(v-cofactor u/12))
  rw [delta, ite_eq_right (by omega)]
  omega

private theorem other_price {u x : ℕ} (hx : x ≤ endpoint u) :
    185000*x < physical u := by
  have low := source_floor u
  change 11279039072366802815226780707611 ≤ src u at low
  change x ≤ src u+6879707135 at hx
  change 185000*x < 196608*src u+212362
  omega

/-- No request of unaffordable price survives below the endpoint except,
possibly, the distinguished live source itself. -/
theorem unpriced_only
    (sharp : ∀ r ∈ paperRequests, ∀ t, parent r t ≤ 196608*source r t+212362)
    (other : ∀ r ∈ paperRequests, r ≠ firstRay → r ≠ secondRay →
      ∀ t, parent r t ≤ 185000*source r t)
    {u x : ℕ} (px : 0 < x) (hx : x ≤ endpoint u)
    (bad : UnpricedSource (physical u) x) : x = src u := by
  obtain ⟨r, mem, t, eq, price, test⟩ := bad
  have hb := sharp r mem t
  rw [eq] at hb
  have hle : src u ≤ x := by
    change 196608*src u+212362 ≤ parent r t at price
    omega
  by_contra neq
  have lt : src u < x := lt_of_le_of_ne hle (Ne.symm neq)
  have hLive : Live x := (live_iff_drops px).2 (by simpa only [← native_size px] using test)
  have impossible (offset : ∃ i : Fin 68, x = src u+delta i.val) : False := by
    obtain ⟨i, hi⟩ := offset
    exact neighbor_not_live u i (hi ▸ hLive)
  by_cases h₁ : r = firstRay
  · subst r
    apply impossible
    exact eq ▸ first_offsets (u := u) (v := t) (eq.symm ▸ lt) (eq.symm ▸ hx)
  by_cases h₂ : r = secondRay
  · subst r
    apply impossible
    exact eq ▸ second_offsets (u := u) (v := t) (eq.symm ▸ lt) (eq.symm ▸ hx)
  have cheap := other r mem h₁ h₂ t
  rw [eq] at cheap
  exact (not_lt_of_ge price) (cheap.trans_lt (other_price hx))

private theorem first_source_eq (u : ℕ) : source firstRay (cofactor u) = src u := (src_eq u).symm

private theorem first_parent_eq (u : ℕ) : parent firstRay (cofactor u) = physical u := by
  rw [physical, src_eq]
  change 22412235390346+21134460321792*cofactor u =
    196608*(113994523+107495424*cofactor u)+212362
  ring

theorem sparse_parent (mem : firstRay ∈ paperRequests) {u : ℕ}
    (live : Live (src u)) : Sparse (physical u) := by
  rw [← first_parent_eq]
  apply sparse_of_request mem (by decide)
  · exact ((OneFamilyPaperRequestBounds.paper_ray_bounds firstRay mem).2 (cofactor u)).2.1
  · rw [first_source_eq, native_size live.1]
    exact (live_iff_drops live.1).1 live

/-- A checked ordinary predecessor settles the single unpriced exception
and makes the whole interval available under the literal original rank. -/
theorem paid_interval
    (sharp : ∀ r ∈ paperRequests, ∀ t, parent r t ≤ 196608*source r t+212362)
    (other : ∀ r ∈ paperRequests, r ≠ firstRay → r ≠ secondRay →
      ∀ t, parent r t ≤ 185000*source r t)
    {u : ℕ} (sB : Sparse (physical u))
    (predecessor : ∃ y j, 0 < y ∧ y < src u ∧ shortcutStep^[j] y = src u)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (physical u)) {x : ℕ}
    (px : 0 < x) (hx : x ≤ endpoint u) : P x ↔ P 1 := by
  obtain ⟨y, j, py, ys, hit⟩ := predecessor
  have wallet : SourceWallet (physical u) y := by
    intro m pm my bad
    have bound : m ≤ endpoint u := by unfold endpoint; omega
    have e := unpriced_only sharp other pm bound bad
    omega
  have yh := label_of_sourceWallet hp sB below py wallet
  have yn := TriplingR3NativeAdapter.labels hp j y
  rw [hit] at yn
  have known : P (src u) ↔ P 1 := yn.symm.trans yh
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N := endpoint u) ?_ x px hx
  intro m pm cap
  by_cases same : m = src u
  · exact ⟨1, by decide, by
      have h := source_floor u
      change 11279039072366802815226780707611 ≤ src u at h
      omega, same.symm ▸ known⟩
  cases live : drops m (Nat.size m) m with
  | true => exact drops_sound hp m _ _ live
  | false =>
    apply OneFamilyPaperSourceRule.sourceRule_paperRequests P hp m pm
    intro r mem t eq
    obtain ⟨stride, bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
    obtain ⟨parentPos, profile, _⟩ := bounds t
    have sr : Sparse (parent r t) :=
      sparse_of_request mem stride profile (by simpa only [eq] using live)
    have hc : parent r t < physical u := by
      by_contra high
      exact same (unpriced_only sharp other (by omega) cap ⟨r, mem, t, eq, Nat.le_of_not_gt high, live⟩)
    apply below (parent r t) parentPos (by omega)
    have rs : V (parent r t) = parent r t := rank_at_sparse sr
    have rb : V (physical u) = physical u := rank_at_sparse sB
    rw [rs, rb]
    exact hc

private theorem cofinal_paid
    (mem : firstRay ∈ paperRequests)
    (sharp : ∀ r ∈ paperRequests, ∀ t, parent r t ≤ 196608*source r t+212362)
    (other : ∀ r ∈ paperRequests, r ≠ firstRay → r ≠ secondRay →
      ∀ t, parent r t ≤ 185000*source r t)
    (predecessor : ∀ u, ∃ y j, 0 < y ∧ y < src u ∧ shortcutStep^[j] y = src u)
    (K : ℕ) : ∃ u, K < src u ∧ Live (src u) ∧ Sparse (physical u) ∧
      ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
        TriplingAgreementBelowWith V P (physical u) →
        ∀ x, 0 < x → x ≤ endpoint u → (P x ↔ P 1) := by
  obtain ⟨u, hk, live⟩ := cofinal_live K
  have sB := sparse_parent mem live
  exact ⟨u, hk, live, sB, fun _ hp below _ px hx =>
    paid_interval sharp other sB (predecessor u) hp below px hx⟩

/-- The exact CRT family using the canonical incidence and the concrete
25-step predecessor. The two shared price bounds are supplied separately. -/
theorem cofinal_at_original_rank_of_prices
    (sharp : ∀ r ∈ paperRequests, ∀ t, parent r t ≤ 196608*source r t+212362)
    (other : ∀ r ∈ paperRequests, r ≠ firstRay → r ≠ secondRay →
      ∀ t, parent r t ≤ 185000*source r t)
    (K : ℕ) : ∃ u, K < src u ∧ Live (src u) ∧ Sparse (physical u) ∧
      ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
        TriplingAgreementBelowWith V P (physical u) →
        ∀ x, 0 < x → x ≤ endpoint u → (P x ↔ P 1) :=
  cofinal_paid firstRay_mem sharp other chart_predecessor K

#print axioms cofinal_at_original_rank_of_prices
#print axioms unpriced_only
#print axioms cofinal_paid

end CollatzConjecture.OriginalSparseRow18717Extension

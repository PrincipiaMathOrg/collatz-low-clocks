import Collatz.Community.Ledger.Profile214ReceiptBlocks
import Collatz.Community.Ledger.Profile214GapThreeF6Fixed
import Collatz.Community.Ledger.Profile214F6TernaryPurchases
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-! The literal original request supporting the variable-clock helper and
the proof that its source survives its full binary horizon. -/
namespace CollatzConjecture.Profile214ReceiptSource

open Function
open OriginalSparsePairedWords (lower_of_prefix)
open Profile214ReceiptBlocks (words clocks oddSteps balance sigma lo_length lo_odds slope_is_ratio all_lower)
open TriplingPhysicalBitHorizonWords (offset itinerary)
open Profile214GapThreeF6 (mass helper lower_helper helper_admission)
open FullHorizonOccupancy (prefix_no_drop full_horizon_of_odd_tail)
open F6SignedReplay (iterate_half)
open TriplingOneFamilySparseRequests (RequestRay parent source drops sparse_of_request)
open TriplingMersenneSupport (paperRequests chunks initialRequests S)
open OneFamilyPaperRequestBounds (decodeChunk)

def request : RequestRay := ⟨622335,497664,2041573258,1632586752⟩

/-- The zero-based original row 12210 is element 48 of chunk 190. -/
theorem request_mem : request ∈ paperRequests := by
  have h : 190 < chunks.length := by decide +kernel
  have row : (decodeChunk (chunks[190]!))[48]?=some request := by decide +kernel
  change request ∈ initialRequests ++ chunks.flatMap decodeChunk
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨chunks[190]!, ?_, List.mem_of_getElem? row⟩
  rw [getElem!_pos chunks 190 h]
  exact List.getElem_mem h

theorem source_price (a : ℕ) : 6561*source request a+6581=2*parent request a := by
  dsimp [source,parent,request]
  omega

theorem old_helper_mass (j : ℕ) : 19683*helper j+331858=33554432*mass j := by
  dsimp [helper,mass]
  omega

theorem source_tie (a : ℕ) : shortcutStep^[11] (source request a)=shortcutStep^[10] (parent request a) := by
  have s : source request a=622335+2^11*(243*a) := by dsimp [source,request]; omega
  have p : parent request a=2041573258+2^10*(1594323*a) := by dsimp [parent,request]; omega
  rw [s,p,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[11] 622335=17943515 by decide +kernel,
    show shortcutStep^[10] 2041573258=17943515 by decide +kernel,
    show shortcutSlope 11 622335=59049 by decide +kernel,
    show shortcutSlope 10 2041573258=9 by decide +kernel]
  ring

private theorem source_front (a : ℕ) {i : ℕ} (hi : i ≤ 11) :
    source request a ≤ shortcutStep^[i] (source request a) := by
  have branches : ∀ k : Fin 12, 2^k.val ≤ shortcutSlope k.val 622335 := by decide +kernel
  have shape : source request a=622335+2^11*(243*a) := by dsimp [source,request]; omega
  have congr : source request a ≡ 622335 [MOD 2^11] := by
    rw [shape]
    simp [Nat.ModEq]
  exact prefix_no_drop (congr.of_dvd (Nat.pow_dvd_pow 2 hi)) (branches ⟨i, by omega⟩)

private theorem source_pos (a : ℕ) : 0 < source request a := by
  dsimp [source,request]
  omega

private theorem no_drop {n y fuel : ℕ} (alive : ∀ i ≤ fuel, n ≤ shortcutStep^[i] y) :
    drops n fuel y = false := by
  induction fuel generalizing y with
  | zero =>
    have bound : n ≤ y := alive 0 (by decide)
    simp [drops,not_lt_of_ge bound]
  | succ fuel ih =>
    have bound : n ≤ y := alive 0 (by omega)
    have tail : ∀ i ≤ fuel, n ≤ shortcutStep^[i] (shortcutStep y) := by
      intro i hi
      rw [←iterate_succ_apply]
      exact alive _ (by omega)
    simp [drops,not_lt_of_ge bound,ih tail]

/-- The pair follows actual ordinary words once its lower affine endpoint is integral. -/
theorem block_paths {u v j a : ℕ}
    (eqn : 2^(clocks u v)*helper j=3^(oddSteps u v)*parent request a+offset (words u v).lo) :
    shortcutStep^[clocks u v] (parent request a)=helper j ∧
      shortcutStep^[clocks u v] (9*parent request a-1)=9*helper j-1 := by
  have p : 0 < parent request a := by dsimp [parent,request]; omega
  have h := OriginalSparsePairedWords.Block.routes (a := words u v) p (helper_admission j).1
    (by rwa [lo_length,lo_odds])
  exact ⟨by simpa only [lo_length] using (itinerary h.1).1,
    by simpa only [(words u v).hi_length,lo_length] using (itinerary h.2).1⟩

theorem size_prices {u v j a : ℕ} (enough : (64:ℚ) ≤ balance u v)
    (eqn : 2^(clocks u v)*helper j=3^(oddSteps u v)*parent request a+offset (words u v).lo) :
    64*parent request a ≤ helper j ∧ parent request a < 27*mass j ∧ source request a < mass j := by
  have le : (3:ℚ)^(oddSteps u v)*(parent request a:ℚ) ≤ (2:ℚ)^(clocks u v)*(helper j:ℚ) := by
    exact_mod_cast (show 3^(oddSteps u v)*parent request a ≤ 2^(clocks u v)*helper j by omega)
  have smaller : balance u v*(parent request a:ℚ) ≤ (helper j:ℚ) := by
    rw [slope_is_ratio, div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (helper j:ℚ)])
  have enoughNat : 64*parent request a ≤ helper j := by
    exact_mod_cast (mul_le_mul_of_nonneg_right enough (by positivity)).trans smaller
  have raw := old_helper_mass j
  have m_pos : 0 < mass j := by dsimp [mass]; omega
  have c_lt : parent request a < 27*mass j := by omega
  have src := source_price a
  exact ⟨enoughNat,c_lt,by omega⟩

private theorem source_after_tie {a i : ℕ} (time : 11 ≤ i) :
    shortcutStep^[i] (source request a)=shortcutStep^[i-11+10] (parent request a) := by
  calc
    _ = shortcutStep^[i-11] (shortcutStep^[11] (source request a)) := by
      rw [←iterate_add_apply,Nat.sub_add_cancel time]
    _ = _ := by rw [source_tie,←iterate_add_apply]

private theorem prefix_until_old_tail {u v j a : ℕ} (enough : (64:ℚ) ≤ balance u v)
    (eqn : 2^(clocks u v)*helper j=3^(oddSteps u v)*parent request a+offset (words u v).lo)
    {i : ℕ} (within : i ≤ clocks u v+18) :
    source request a ≤ shortcutStep^[i] (source request a) := by
  by_cases early : i ≤ 11
  · exact source_front a early
  have transfer := source_after_tie (a := a) (show 11 ≤ i by omega)
  rw [transfer]
  have sourcePrice := source_price a
  have p : 0 < parent request a := by dsimp [parent,request]; omega
  have paired := OriginalSparsePairedWords.Block.routes (a := words u v) p (helper_admission j).1
    (by rwa [lo_length,lo_odds])
  let k := i-11+10
  change source request a ≤ shortcutStep^[k] (parent request a)
  by_cases inside : k ≤ clocks u v
  · have pre := lower_of_prefix paired.1 (all_lower enough) (by simpa only [lo_length] using inside)
    have srcLe : (source request a:ℚ) ≤ sigma*(parent request a:ℚ) := by
      have raw : 6561*(source request a:ℚ)+6581=2*(parent request a:ℚ) := by exact_mod_cast sourcePrice
      dsimp [sigma]
      linarith only [raw, show (0:ℚ) ≤ (parent request a:ℚ) by positivity]
    exact_mod_cast srcLe.trans pre
  · have path := (block_paths eqn).1
    have after : k = (k-clocks u v)+clocks u v := by omega
    conv_rhs => rw [after,iterate_add_apply,path]
    have last : k-clocks u v ≤ 17 := by dsimp [k] at *; omega
    have bank : 2^17*source request a ≤ helper j := by
      have near := (size_prices enough eqn).1
      omega
    have larger := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) last
    have half := iterate_half (k-clocks u v) (helper j)
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ larger).trans (bank.trans half)) (by positivity)

theorem old_lower_seventeen (j : ℕ) : shortcutStep^[17] (helper j)=256*mass j-1 := by
  rw [iterate_succ_apply',lower_helper]
  have positive : 0 < mass j := by dsimp [mass]; omega
  rw [TowerJumpIsCollatz.ss_even _ (by omega)]
  omega

private theorem at_tail {u v j a : ℕ}
    (eqn : 2^(clocks u v)*helper j=3^(oddSteps u v)*parent request a+offset (words u v).lo) :
    shortcutStep^[clocks u v+18] (source request a)=256*mass j-1 := by
  rw [source_after_tie (by omega : 11 ≤ clocks u v+18),
    show clocks u v+18-11+10=17+clocks u v by omega,iterate_add_apply,(block_paths eqn).1,
    old_lower_seventeen]

private theorem extra_growth {a q : ℕ} (small : 2*q ≤ a) : 2^(a+q) ≤ (3:ℕ)^a := by
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le small
  rw [eq, show 2*q+r+q=3*q+r by omega, pow_add (2:ℕ) (3*q) r,
    pow_add (3:ℕ) (2*q) r, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (2:ℕ)^3 ≤ 3^2) q)
    (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) r)

/-- The explicit request survives the original full binary horizon. -/
theorem row_sparse {j h w u v a : ℕ} (phase : F6Request.Phase j h w) (enough : (64:ℚ) ≤ balance u v)
    (eqn : 2^(clocks u v)*helper j=3^(oddSteps u v)*parent request a+offset (words u v).lo) :
    S (parent request a) := by
  let X := source request a
  have pos : 0 < X := source_pos a
  have size : X.size=X.log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))
  have low := (size_prices enough eqn).2.2
  change X< mass j at low
  have horizon : X.log2+1 ≤ h+h/256 := by
    rw [←size]
    exact Nat.size_le.mpr (low.trans_le (F6Request.phase_mass_bounds phase).2)
  have prefixProof : ∀ i ≤ clocks u v+18, X ≤ shortcutStep^[i] X :=
    fun _ i_le => prefix_until_old_tail enough eqn i_le
  have div : 2^(h+8) ∣ shortcutStep^[clocks u v+18] X+1 := by
    rw [at_tail eqn]
    have mt : 0 < 256*mass j := by dsimp [mass]; omega
    rw [Nat.sub_add_cancel mt,phase.1, pow_add]
    refine ⟨w,?_⟩
    ring
  have growth : 2^(h+8+h/256) ≤ (3:ℕ)^(h+8) := extra_growth (by omega)
  have lives : ∀ i ≤ X.log2+1, X ≤ shortcutStep^[i] X :=
    full_horizon_of_odd_tail pos prefixProof div (hlog := by omega) growth
  have dropsFail : drops X X.size X=false := no_drop (by simpa only [size] using lives)
  exact sparse_of_request request_mem (by decide) (by dsimp [request,parent]; omega) dropsFail

#print axioms request_mem
#print axioms block_paths
#print axioms size_prices
#print axioms row_sparse

end CollatzConjecture.Profile214ReceiptSource

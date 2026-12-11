import Collatz.Community.Ledger.DeepMersenneMixedPurchase
import Collatz.Community.Ledger.DeepTowerBinaryBudget
import Collatz.Ledger.MixedResiduesMore

/-!
# A binary edge at half the physical sparse parent

For `B = 10 + 144*k` put `v = B/2` and `x = 2 + 27*k`. Four steps send
`B` to `x`, five send `4*v-1` to `9*x-1`, and `8*v-1` joins `9*B-1`.
Thus `Q P x` is exactly the agreement with the lower end of this one binary
edge. At dyadic depth at least 77 both lower labels are paid by the original
sparse rank. There the callback is equivalent to the binary comparison at the
specified `v`. The lower physical payment is the published Mersenne-lift lemma.
-/

namespace CollatzConjecture.SparsePhysicalBinary

open Function
open TriplingOneFamilySparseRequests (Q)

abbrev parent (k : ℕ) := 10+144*k
abbrev wallet (k : ℕ) := 5+72*k
abbrev transverse (k : ℕ) := 2+27*k

/-- Both directions of the binary comparison. -/
def Edge (P : ℕ → Prop) (u : ℕ) : Prop := P (4*u-1) ↔ P (8*u-1)

private theorem lower_four (k : ℕ) : shortcutStep^[4] (parent k)=transverse k := by
  rw [show parent k=10+2^4*(9*k) by unfold parent;ring,shortcutIterate_add_pow,
    show shortcutStep^[4] 10=2 by decide,show shortcutSlope 4 10=3 by decide]
  unfold transverse;ring

private theorem sibling_five (k : ℕ) : shortcutStep^[5] (4*wallet k-1)=9*transverse k-1 := by
  rw [show 4*wallet k-1=19+2^5*(9*k) by unfold wallet;omega,shortcutIterate_add_pow,
    show shortcutStep^[5] 19=17 by decide,show shortcutSlope 5 19=27 by decide]
  unfold transverse;omega

private theorem join_upper (k : ℕ) : shortcutStep^[3] (8*wallet k-1)=shortcutStep (9*parent k-1) := by
  rw [show 8*wallet k-1=39+2^3*(72*k) by unfold wallet;omega,shortcutIterate_add_pow,
    show shortcutStep^[3] 39=134 by decide,show shortcutSlope 3 39=27 by decide]
  unfold parent
  rw [shortcutStep,ite_eq_right (show ¬Even (9*(10+144*k)-1) by rw [Nat.even_iff];omega)]
  omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))

include hp

private theorem physical_labels (k : ℕ) :
    (P (parent k) ↔ P (transverse k)) ∧
    (P (4*wallet k-1) ↔ P (9*transverse k-1)) ∧
    (P (8*wallet k-1) ↔ P (9*parent k-1)) := by
  refine ⟨?_,?_,?_⟩
  · rw [← lower_four k]; exact TrivialCycleLadder.label_iterate hp _ _
  · rw [← sibling_five k]; exact TrivialCycleLadder.label_iterate hp _ _
  · apply (TrivialCycleLadder.label_iterate hp 3 _).trans
    rw [join_upper k];exact (hp _).symm

/-- At every index, the transverse comparison identifies the parent with the
lower endpoint of the binary edge at exactly half the parent. -/
theorem transverse_iff (k : ℕ) :
    Q P (transverse k) ↔ (P (parent k) ↔ P (4*wallet k-1)) := by
  obtain ⟨a,b,_⟩ := physical_labels hp k
  change (P (transverse k) ↔ P (9*transverse k-1)) ↔ _
  rw [a,b]

/-- The transverse comparison is equivalent to agreement between the physical
callback and the binary edge. This identity has no price or support premise. -/
theorem comparison_triangle (k : ℕ) :
    Q P (transverse k) ↔ (Q P (parent k) ↔ Edge P (wallet k)) := by
  rw [transverse_iff hp k]
  unfold Q Edge
  rw [(physical_labels hp k).2.2]
  tauto

private theorem sibling_cofactor {k d w : ℕ} (row : 243*k+17=2^d*w) :
    P (4*wallet k-1) ↔ P w := by
  have lower := (physical_labels hp k).2.1
  rw [show 9*transverse k-1=243*k+17 by unfold transverse;omega,row] at lower
  have hh := TrivialCycleLadder.label_iterate hp d (2^d*w)
  rw [shortcutFork_halvings] at hh
  exact lower.trans hh

omit hp in
private theorem cofactor_price {k d w : ℕ} (hd : 19≤d) (row : 243*k+17=2^d*w) :
    196609*w ≤ parent k := by
  have pow := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) hd)
  change 524288*w ≤ 2^d*w at pow
  unfold parent;omega

/-- At a sparse parent of depth at least 77, Below pays the lower endpoint of
the binary edge and the physical lower arm. -/
theorem deep_lower_labels {k d w : ℕ} (hd : 77≤d) (wp : 0<w) (row : 243*k+17=2^d*w)
    (hs : TriplingMersenneSupport.S (parent k))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (parent k)) :
    (P (parent k) ↔ P 1) ∧ (P (4*wallet k-1) ↔ P 1) := by
  obtain ⟨lp,fee⟩ := TriplingFixedHeightMersenneLifts.lower_cheap k d w hd wp row
  exact ⟨(TrivialCycleLadder.label_iterate hp 81 _).trans
    (OneFamilyStepBridge.labels_of_sparse_below hp hs below lp fee),
    (sibling_cofactor hp row).trans (OneFamilyStepBridge.labels_of_sparse_below hp hs below wp
      (cofactor_price (by omega) row))⟩

/-- Two and three ordinary odd steps respectively send the endpoints of the
binary edge to the grade-two and grade-three towers over the same cofactor. -/
theorem edge_iff_tower {v : ℕ} (vp : 0<v) :
    Edge P v ↔ (P (9*v-1) ↔ P (27*v-1)) := by
  have a := TrivialCycleLadder.label_iterate hp 2 (2^2*v-1)
  have b := TrivialCycleLadder.label_iterate hp 3 (2^3*v-1)
  rw [TriplingProfile214ThickOriginalS.odd_run_endpoint 2 v vp] at a
  rw [TriplingProfile214ThickOriginalS.odd_run_endpoint 3 v vp] at b
  change P (4*v-1) ↔ P (9*v-1) at a
  change P (8*v-1) ↔ P (27*v-1) at b
  unfold Edge;rw [a,b]

/-- Under the original sparse Below, the full deep callback is exactly one
binary comparison at `5+72*k`, with no extra comparison at another wallet. -/
theorem deep_iff_edge {k d w : ℕ} (hd : 77≤d) (wp : 0<w) (row : 243*k+17=2^d*w)
    (hs : TriplingMersenneSupport.S (parent k))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (parent k)) :
    Q P (parent k) ↔ Edge P (wallet k) := by
  obtain ⟨a,b⟩ := deep_lower_labels hp hd wp row hs below
  exact (comparison_triangle hp k).mp ((transverse_iff hp k).mpr (a.trans b.symm))

/-- The precise tower representative has residue one modulo four and is exactly
half the original rank. -/
theorem deep_named_tower {k d w : ℕ} (hd : 77≤d) (wp : 0<w) (row : 243*k+17=2^d*w)
    (hs : TriplingMersenneSupport.S (parent k))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (parent k)) :
    (wallet k)%4=1 ∧ 2*wallet k=parent k ∧
    (Q P (parent k) ↔ (P (9*wallet k-1) ↔ P (27*wallet k-1))) := by
  exact ⟨by unfold wallet;omega,by unfold wallet parent;omega,
    (deep_iff_edge hp hd wp row hs below).trans (edge_iff_tower hp (by unfold wallet;omega))⟩

/-- With the label of one true, a deep failed callback fails the directed
binary edge at the named wallet itself. -/
theorem deep_failure {k d w : ℕ} (h1 : P 1) (hd : 77≤d) (wp : 0<w) (row : 243*k+17=2^d*w)
    (hs : TriplingMersenneSupport.S (parent k))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (parent k))
    (miss : ¬Q P (parent k)) : P (4*wallet k-1) ∧ ¬P (8*wallet k-1) := by
  have lower := (deep_lower_labels hp hd wp row hs below).2.mpr h1
  exact ⟨lower,fun upper => miss ((deep_iff_edge hp hd wp row hs below).mpr
    ⟨fun _ => upper,fun _ => lower⟩)⟩

/-- At all depths, a failure is either at the named edge or at a wallet bounded
by three times the larger of two physical lower representatives. -/
theorem failed_named_or_small {k d w : ℕ} (h1 : P 1) (wp : 0<w)
    (row : 243*k+17=2^d*w) (miss : ¬Q P (parent k)) :
    (P (4*wallet k-1) ∧ ¬P (8*wallet k-1)) ∨
    ∃ u : ℕ, 0<u ∧ u ≤ 3*max (1+18*k) w ∧ P (4*u-1) ∧ ¬P (8*u-1) := by
  classical
  by_cases cheap : ∃ u : ℕ, 0<u ∧ u ≤ 3*max (1+18*k) w ∧ P (4*u-1) ∧ ¬P (8*u-1)
  · exact Or.inr cheap
  have known (z : ℕ) (zp : 0<z) (cap : z ≤ max (1+18*k) w) : P z := by
    apply DeepTowerBinaryBudget.label_below_three hp z h1 _ z zp le_rfl
    intro u up bound lower
    by_contra bad
    exact cheap ⟨u,up,by omega,lower,bad⟩
  have first : shortcutStep (1+18*k)=transverse k := by
    rw [shortcutStep,ite_eq_right (show ¬Even (1+18*k) by rw [Nat.even_iff];omega)]
    unfold transverse;omega
  have low := (hp (1+18*k)).mp (known _ (by omega) (le_max_left ..))
  rw [first] at low
  have orig := (physical_labels hp k).1.mpr low
  have sibling := (sibling_cofactor hp row).mpr (known w wp (le_max_right ..))
  exact Or.inl ⟨sibling,fun high => miss ⟨fun _ => (physical_labels hp k).2.2.mp high,fun _ => orig⟩⟩

/-- From depth four, the named half-parent is isolated. Every other witness
needed in the dichotomy lies at or below `(3*B-6)/8`. -/
theorem failed_edge_le_half {k d w : ℕ} (h1 : P 1) (hd : 4≤d) (wp : 0<w)
    (row : 243*k+17=2^d*w) (miss : ¬Q P (parent k)) :
    ∃ u : ℕ, 0<u ∧ u≤wallet k ∧ (u=wallet k ∨ 8*u≤3*parent k-6) ∧
      P (4*u-1) ∧ ¬P (8*u-1) := by
  obtain named | ⟨u,up,bound,failed⟩ := failed_named_or_small hp h1 wp row miss
  · exact ⟨_,by unfold wallet;omega,le_rfl,Or.inl rfl,named⟩
  · have scale := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) hd)
    change 16*w≤2^d*w at scale
    rw [max_eq_left (by omega)] at bound
    exact ⟨u,up,by unfold wallet;omega,Or.inr (by unfold parent;omega),failed⟩

omit hp in
/-- Every height at least 78 supplies cofinally many actual sparse parents at
which the original Below pays this specific edge and both equivalent towers. -/
theorem cofinal_paid_edge (L N bound : ℕ) (hL : 78≤L) :
    ∃ p : DeepMersenneMixedPurchase.Purchase L N, bound<p.k ∧ 3^N ∣ p.k ∧
      TriplingMersenneSupport.S (parent p.k) ∧ (wallet p.k)%4=1 ∧
      ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (parent p.k) →
        Edge P (wallet p.k) ∧ (P (9*wallet p.k-1) ↔ P (27*wallet p.k-1)) := by
  obtain ⟨p,hk,_,_⟩ := DeepMersenneMixedPurchase.cofinal_purchase L N bound hL
  have hs := p.live_window_exclusion.1
  refine ⟨p,hk,p.center,hs,by unfold wallet;omega,?_⟩
  intro P hp below
  have edge := (deep_iff_edge hp (by omega) p.w_pos p.row hs below).mp (p.paid_tower hp below).1
  exact ⟨edge,(edge_iff_tower hp (by unfold wallet;omega)).mp edge⟩

end CollatzConjecture.SparsePhysicalBinary

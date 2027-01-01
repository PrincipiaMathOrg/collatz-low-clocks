import Collatz.Community.Ledger.OneFamilyQ0CofinalIncidence
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.TriplingBinarySurvivalRays
import Mathlib.Tactic.Ring
import Mathlib.Order.InitialSeg

namespace CollatzConjecture.OneFamilyQ0CofinalPurchase
open OneFamilyQ0CofinalIncidence (issuer competitor owners)
open TriplingOneFamilySparseRequests (source parent drops Q)
open TriplingMersenneSupport (paperRequests S)
open OneFamilyChainEndToEnd (V label_iterate)

abbrev buyer (w : ℕ) := 64397314522 + 123834728448*w
abbrev donor (w : ℕ) := 40202926426 + 77309411328*w
private abbrev sourceB (w : ℕ) := 257589258087 + 495338913792*w
private abbrev sourceD (w : ℕ) := 160811705703 + 309237645312*w
private abbrev Live (n : ℕ) := drops n n.size n = false

private theorem affine (h a s w : ℕ) (dvd : 2^h ∣ s) :
    shortcutStep^[h] (a+s*w) =
      shortcutStep^[h] a + (shortcutSlope h a*(s/2^h))*w := by
  obtain ⟨r,rfl⟩ := dvd
  rw [Nat.mul_assoc,shortcutIterate_add_pow,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0<2^h)]
  simp only [Nat.mul_assoc]

private theorem same (h k a b s d w : ℕ) (hs : 2^h ∣ s) (hd : 2^k ∣ d)
    (check : (shortcutStep^[h] a, shortcutSlope h a*(s/2^h)) =
      (shortcutStep^[k] b, shortcutSlope k b*(d/2^k))) :
    shortcutStep^[h] (a+s*w) = shortcutStep^[k] (b+d*w) := by
  rw [affine _ _ _ _ hs, affine _ _ _ _ hd]
  exact congrArg (fun p : ℕ × ℕ => p.1+p.2*w) check

theorem both_ports (w : ℕ) :
    shortcutStep^[21] (buyer w) = shortcutStep^[33] (donor w) ∧
    9*buyer w-1 = shortcutStep^[12] (9*donor w-1) := by
  constructor
  · exact same 21 33 64397314522 40202926426 123834728448 77309411328 w (by decide) (by decide) (by decide +kernel)
  · have a : 9*buyer w-1 = 579575830697 + 1114512556032*w := by unfold buyer; omega
    have b : 9*donor w-1 = 361826337833 + 695784701952*w := by unfold donor; omega
    rw [a,b]
    exact same 0 12 _ _ _ _ w (by decide) (by decide) (by decide +kernel)

private theorem source_meet (w : ℕ) : shortcutStep^[14] (sourceD w) = shortcutStep^[2] (sourceB w) := by
  exact same 14 2 160811705703 257589258087 309237645312 495338913792 w (by decide) (by decide) (by decide +kernel)

private theorem donor_prefix (w i : ℕ) (hi : i ≤ 14) : sourceD w ≤ shortcutStep^[i] (sourceD w) := by
  have checks : ∀ j : Fin 15,
      2^j.val ∣ 309237645312 ∧ 160811705703 ≤ shortcutStep^[j.val] 160811705703 ∧
      309237645312 ≤ shortcutSlope j.val 160811705703 * (309237645312 / 2^j.val) := by decide +kernel
  obtain ⟨dvd,head,slope⟩ := checks ⟨i,by omega⟩
  rw [affine i _ _ _ dvd]
  exact Nat.add_le_add head (Nat.mul_le_mul_right w slope)

private theorem drop_at (n : ℕ) : ∀ h x : ℕ, 0 < shortcutStep^[h] x →
    shortcutStep^[h] x<n → drops n h x=true
  | 0,x,p,lt => decide_eq_true ⟨p,lt⟩
  | h+1,x,p,lt => by
      change (_ || drops n h (shortcutStep x))=true
      apply Bool.or_eq_true_iff.mpr
      right
      exact drop_at n h _ p lt

private theorem clean_of_above (n : ℕ) : ∀ h x : ℕ, (∀ i ≤ h, n ≤ shortcutStep^[i] x) →
    drops n h x=false
  | 0,x,above => by
      have := above 0 le_rfl
      change n ≤ x at this
      change decide (0<x ∧ x<n) = false
      simp only [decide_eq_false_iff_not]; omega
  | h+1,x,above => by
      have zero := above 0 (by omega)
      change n ≤ x at zero
      have head : decide (0<x ∧ x<n)=false := by simp only [decide_eq_false_iff_not]; omega
      change (_ || drops n h (shortcutStep x))=false
      rw [head]
      apply clean_of_above
      intro i hi
      exact above (i+1) (by omega)

private theorem pos_iter (i x : ℕ) (hx : 0<x) : 0<shortcutStep^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize shortcutStep^[i] x=y at *
    simp only [shortcutStep,Nat.even_iff]
    split <;> omega

private theorem stays {n : ℕ} (hn : 0<n) (live : Live n) (i : ℕ) (hi : i ≤ n.size) :
    n ≤ shortcutStep^[i] n := by
  by_contra! lt
  have d := TriplingOneFamilySparseRequests.drops_mono n n.size i n hi
    (drop_at n i n (pos_iter i n hn) lt)
  exact Bool.noConfusion (d.symm.trans live)

private theorem transfer_live (w : ℕ) (live : Live (sourceB w)) : Live (sourceD w) := by
  apply clean_of_above
  intro i hi
  by_cases early : i ≤ 14
  · exact donor_prefix w i early
  · obtain ⟨k,clock⟩ := Nat.exists_eq_add_of_le (by omega : 14 ≤ i)
    have order : sourceD w ≤ sourceB w := by unfold sourceD sourceB; omega
    have time := Nat.size_le_size order
    have pos : 0 < sourceB w := by unfold sourceB; omega
    have later := stays pos live (k+2) (by omega)
    rw [clock,Nat.add_comm 14 k,Function.iterate_add_apply,source_meet]
    rw [←Function.iterate_add_apply]
    exact order.trans later

private theorem blocked (w : ℕ) : ¬Live (108670468255 + 208971104256*w) := by
  intro live
  let n := 108670468255 + 208971104256*w
  have eq : shortcutStep^[16] n = 97913856202+188286357654*w := by
    rw [affine 16 _ _ _ (by decide)]
    rfl
  have size := Nat.size_le_size (Nat.le_add_right 108670468255 (208971104256*w))
  have bound : 16 ≤ (108670468255:ℕ).size := by decide
  have h := stays (n:=n) (by dsimp [n]; omega) live 16 (bound.trans size)
  rw [eq] at h
  dsimp [n] at h
  omega

private theorem live_of_buyer (w : ℕ) (hit : S (buyer w)) : Live (sourceB w) := by
  obtain ⟨r,mem,t,_,eq,_,live⟩ := TriplingOneFamilySparseRequests.sparse_iff.mp hit
  rcases owners mem eq with rfl | rfl
  · change 154+144*t=64397314522+123834728448*w at eq
    change Live (615+576*t) at live
    have e : 615+576*t=sourceB w := by unfold sourceB; omega
    rwa [e] at live
  · change 330202+294912*t=64397314522+123834728448*w at eq
    change Live (557215+497664*t) at live
    have e : 557215+497664*t=108670468255+208971104256*w := by omega
    rw [e] at live
    exact (blocked w live).elim

private theorem issuer_mem : issuer ∈ paperRequests := by
  apply List.mem_append_left
  decide +kernel

theorem donor_retained (w : ℕ) (hit : S (buyer w)) : S (donor w) := by
  let t := 279186988+536870912*w
  have eq : parent issuer t = donor w := by
    change 154+144*(279186988+536870912*w) = _; unfold donor; omega
  have e : source issuer t = sourceD w := by
    change 615+576*(279186988+536870912*w) = _; unfold sourceD; omega
  rw [←eq]
  apply TriplingOneFamilySparseRequests.sparse_of_request issuer_mem (by decide)
  · rw [eq]; unfold donor; omega
  · rw [e]
    exact transfer_live w (live_of_buyer w hit)

theorem original_price (w : ℕ) (hit : S (buyer w)) :
    V (donor w)=donor w ∧ V (buyer w)=buyer w ∧ V (donor w)<V (buyer w) := by
  have a : V (donor w)=donor w := TriplingOneFamilySparseRequests.rank_at_sparse (donor_retained w hit)
  have b : V (buyer w)=buyer w := TriplingOneFamilySparseRequests.rank_at_sparse hit
  exact ⟨a,b,by rw [a,b]; unfold buyer donor; omega⟩

theorem purchase (w : ℕ) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hit : S (buyer w)) (below : TriplingAgreementBelowWith V P (buyer w)) : Q P (buyer w) := by
  obtain ⟨lo,hi⟩ := both_ports w
  have paid := below (donor w) (by unfold donor; omega) (by unfold donor; omega) (original_price w hit).2.2
  have lower := (label_iterate hp 21 (buyer w)).trans
    ((Iff.of_eq (congrArg P lo)).trans (label_iterate hp 33 (donor w)).symm)
  have upper := (Iff.of_eq (congrArg P hi)).trans (label_iterate hp 12 (9*donor w-1)).symm
  exact lower.trans (paid.trans upper.symm)

theorem step_on : OneFamilyResidual.StepOn (fun c => ∃ w, c = buyer w) := by
  intro P hp c _ hit chart below
  obtain ⟨w,rfl⟩ := chart
  exact purchase w hp hit below

private theorem three_period (k : ℕ) : ∃ p z : ℕ, 0 < p ∧ 2^p = 1+3^(k+1)*z := by
  induction k with
  | zero => exact ⟨2,1,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨p,z,pos,e⟩ := ih
    refine ⟨p*3,z*(1+3^(k+1)*z+3^k*z*(3^(k+1)*z)),by omega,?_⟩
    rw [pow_mul,e]
    simp only [pow_succ]
    ring

/-- Retention is nonvacuous arbitrarily far out on the purchased ray. -/
theorem cofinal_retention (limit : ℕ) : ∃ w, limit < buyer w ∧ S (buyer w) := by
  obtain ⟨p,z,hp,period⟩ := three_period 27
  have fixed (w : ℕ) : shortcutStep^[23] (sourceB w) = 11896533528536+22876792454961*w := by
    rw [affine 23 _ _ _ (by decide)]
    rfl
  have prefix_ok (w : ℕ) (_ : 0 ≤ w) (i : ℕ) (hi : i ≤ 23) :
      sourceB w ≤ shortcutStep^[i] (sourceB w) := by
    have checks : ∀ j : Fin 24, 2^j.val ∣ 495338913792 ∧
        257589258087 ≤ shortcutStep^[j.val] 257589258087 ∧
        495338913792 ≤ shortcutSlope j.val 257589258087*(495338913792/2^j.val) := by decide +kernel
    obtain ⟨dvd,head,slope⟩ := checks ⟨i,by omega⟩
    rw [affine i _ _ _ dvd]
    exact Nat.add_le_add head (Nat.mul_le_mul_right w slope)
  obtain ⟨w,big,survives⟩ := TriplingBinarySurvivalRays.infinitely_many
    (v := 22876792454961) (by decide) hp period fixed prefix_ok (limit+1)
  refine ⟨w,by unfold buyer; omega,?_⟩
  let t := 447203572+859963392*w
  have eq : parent issuer t = buyer w := by
    change 154+144*(447203572+859963392*w) = _; unfold buyer; omega
  have e : source issuer t = sourceB w := by
    change 615+576*(447203572+859963392*w) = _; unfold sourceB; omega
  rw [←eq]
  apply TriplingOneFamilySparseRequests.sparse_of_request issuer_mem (by decide)
  · rw [eq]; unfold buyer; omega
  · rw [e]
    exact clean_of_above _ _ _ survives

-- The landed parent's pruning lemmas are private. Recheck their proof bodies
-- here against the public search and residual definitions.
open TriplingShortAncestorResidual (search)

private def bound (B : ℕ) : ℕ → ℕ
  | 0 => B / 196609
  | h+1 => (3*bound B h+1)/2

private theorem base_le (B h : ℕ) : B/196609 ≤ bound B h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [bound]; omega

private theorem far_empty (B h x : ℕ) (far : bound B h < x) : search B h x = false := by
  induction h generalizing x with
  | zero =>
    change decide (0 < x ∧ 196609*x ≤ B) = false
    change B/196609 < x at far
    simp only [decide_eq_false_iff_not]
    omega
  | succ h ih =>
    have cash := base_le B (h+1)
    have fee : decide (0 < x ∧ 196609*x ≤ B) = false := by
      simp only [decide_eq_false_iff_not]; omega
    change (decide (0 < x ∧ 196609*x ≤ B) || search B h (2*x) ||
      (decide (x%3=2) && search B h ((2*x-1)/3))) = false
    rw [bound] at far
    rw [fee, ih (2*x) (by omega)]
    by_cases ph : x%3=2
    · rw [ih ((2*x-1)/3) (by omega)]
      simp
    · simp [ph]

private theorem multiple_empty (B h x : ℕ) (phase : x%3=0) (expensive : B/196609<x) :
    search B h x = false := by
  have fee : decide (0 < x ∧ 196609*x ≤ B) = false := by
    simp only [decide_eq_false_iff_not]; omega
  induction h generalizing x with
  | zero => exact fee
  | succ h ih =>
    change (decide (0 < x ∧ 196609*x ≤ B) || search B h (2*x) ||
      (decide (x%3=2) && search B h ((2*x-1)/3))) = false
    rw [fee, ih (2*x) (by omega) (by omega) (by simp only [decide_eq_false_iff_not]; omega)]
    simp [phase]

private def pruned (B : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0 < x ∧ 196609*x ≤ B)
  | h+1, x =>
    if bound B (h+1) < x ∨ (x%3=0 ∧ B/196609<x) then false
    else decide (0 < x ∧ 196609*x ≤ B) || pruned B h (2*x) ||
      (decide (x%3=2) && pruned B h ((2*x-1)/3))

private theorem pruned_eq (B h x : ℕ) : pruned B h x = search B h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    rw [pruned]
    split
    next blocked =>
      rcases blocked with far | ⟨phase, fee⟩
      · exact (far_empty B (h+1) x far).symm
      · exact (multiple_empty B (h+1) x phase fee).symm
    next =>
      change (_ || _ || (_ && _)) = (_ || _ || (_ && _))
      rw [ih,ih]
      rfl

private theorem reject_lower {k c : ℕ} (coordinate : 10+144*k=c)
    (fw : ResistantTwoBlockNative.forwardCheck c c = false)
    (bk : TriplingExactWordDecision.bank c c = false)
    (short : search c (TriplingSymmetricResidual.clock c) c = false)
    (full : search c (c.log2+1) c = false) :
    TriplingFullHorizonResidual.test4 k = false := by
  delta TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  simp only [coordinate, fw, bk, short, full, Bool.false_or, Bool.false_and]



set_option maxRecDepth 32768 in
theorem base_guards : S (buyer 0) ∧ TriplingFullHorizonResidual.Residual4 (buyer 0) := by
  constructor
  · change S (parent issuer 447203572)
    apply TriplingOneFamilySparseRequests.sparse_of_request issuer_mem (by decide) (by decide +kernel)
    decide +kernel
  · change TriplingFullHorizonResidual.test4 (64397314522/144) = false
    apply reject_lower (c := 64397314522) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · rw [← pruned_eq]
      decide +kernel
    · rw [← pruned_eq]
      decide +kernel

end CollatzConjecture.OneFamilyQ0CofinalPurchase

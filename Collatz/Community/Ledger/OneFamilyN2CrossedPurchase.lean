import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.TriplingPaperPackedTable
import Collatz.Community.Ledger.TriplingBinarySurvivalRays
import Mathlib.Tactic.Ring
import Mathlib.Order.InitialSeg

namespace CollatzConjecture.OneFamilyN2CrossedPurchase
open TriplingMersenneSupport (paperRequests S)
open TriplingOneFamilySparseRequests (parent source drops Q)
open OneFamilyChainEndToEnd (V label_iterate)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def issuer : TriplingOneFamilySparseRequests.RequestRay := ⟨1990639, 995328, 2717887546, 1358954496⟩
def buyer (w : ℕ) := 3846641955870985936509283707162819487164509242 + 4128372875807361553411988066216635585303412736 * w
def donor (w : ℕ) := 857030276269922675982700606959073390354 + 919799811598869109911291833232352346112 * w
private abbrev sourceB (w : ℕ) := 2817364713772694777716760527707143179075567 + 3023710602397969887752920946936012391579648 * w

open TriplingPaperOccupancyCensus in
theorem issuer_mem : issuer ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  let chunk := numericGroup15[1]'(by decide)
  apply List.mem_flatMap.mpr
  refine ⟨chunk, List.mem_flatten.mpr ⟨numericGroup15, ?_, ?_⟩, ?_⟩
  · exact List.getElem_mem (l := verifiedPackedGroups) (n := 15) (by decide)
  · exact List.getElem_mem (l := numericGroup15) (n := 1) (by decide)
  · decide +kernel

theorem original_addresses (w : ℕ) :
    buyer w = parent issuer (2830589226639554777637884725143011326 + 3037903688430316325626246771854114816 * w) ∧
    donor w = 83382330748690 + 190210142896128 * (4505702289167297372585888 + 4835703278458516698824704 * w) := by
  change 3846641955870985936509283707162819487164509242 + 4128372875807361553411988066216635585303412736 * w = 2717887546 + 1358954496 * _ ∧ _
  unfold donor
  constructor <;> omega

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

theorem crossed_ports (w : ℕ) :
    shortcutStep^[27] (buyer w) = shortcutStep^[100] (9 * donor w - 1) ∧
    shortcutStep^[39] (9 * buyer w - 1) = shortcutStep^[112] (donor w) := by
  have a : 9 * buyer w - 1 = 34619777602838873428583553364465375384480583177 + 37155355882266253980707892595949720267730714624 * w := by unfold buyer; omega
  have b : 9 * donor w - 1 = 7713272486429304083844305462631660513185 + 8278198304389821989201626499091171115008 * w := by unfold donor; omega
  rw [a,b]
  constructor
  · exact same 27 100 3846641955870985936509283707162819487164509242 7713272486429304083844305462631660513185 4128372875807361553411988066216635585303412736 8278198304389821989201626499091171115008 w (by decide) (by decide) (by decide +kernel)
  · exact same 39 112 34619777602838873428583553364465375384480583177 857030276269922675982700606959073390354 37155355882266253980707892595949720267730714624 919799811598869109911291833232352346112 w (by decide) (by decide) (by decide +kernel)

theorem original_prices (v : ℕ) (retained : TriplingMersenneSupport.S (buyer v)) :
    V (buyer v) = buyer v ∧ V (donor v) = 9 * 196609 * donor v ∧
    2000 * V (donor v) < 789 * V (buyer v) := by
  have hd : donor v % 144 = 82 := by unfold donor; omega
  have outside : ¬ TriplingOneFamilySparseRequests.sparse Nat.size
      TriplingMersenneSupport.paperRequests (donor v) = true := by
    intro member
    have := TriplingOneFamilySparseRequests.sparse_profile member
    omega
  have src : V (buyer v) = buyer v := TriplingOneFamilySparseRequests.rank_at_sparse retained
  have dst : V (donor v) = 9 * 196609 * donor v := by
    simp only [V, TriplingOneFamilySparseRequests.rank, ite_eq_right outside]
  refine ⟨src, dst, ?_⟩
  rw [src, dst]
  unfold buyer donor
  omega

theorem comparison_iff (w : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) : Q P (buyer w) ↔ Q P (donor w) := by
  have label (h k x y : ℕ) (hit : shortcutStep^[h] x = shortcutStep^[k] y) : P x ↔ P y :=
    (label_iterate inv h x).trans ((Iff.of_eq (congrArg P hit)).trans (label_iterate inv k y).symm)
  obtain ⟨lo,hi⟩ := crossed_ports w
  have l := label 27 100 _ _ lo
  have u := label 39 112 _ _ hi
  exact ⟨fun here => u.symm.trans (here.symm.trans l), fun paid => l.trans (paid.symm.trans u.symm)⟩

theorem purchase (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (retained : TriplingMersenneSupport.S (buyer v))
    (below : TriplingAgreementBelowWith V P (buyer v)) : Q P (buyer v) := by
  have prices := (original_prices v retained).2.2
  apply (comparison_iff v inv).mpr
  exact below (donor v) (by unfold donor; omega) (by unfold donor; omega) (by omega)

theorem step_on : OneFamilyResidual.StepOn (fun b => ∃ w, b = buyer w) := by
  intro P hp c _ retained chart below
  obtain ⟨w,rfl⟩ := chart
  exact purchase w hp retained below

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

private theorem three_period (k : ℕ) : ∃ p z : ℕ, 0 < p ∧ 2^p = 1+3^(k+1)*z := by
  induction k with
  | zero => exact ⟨2,1,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨p,z,pos,e⟩ := ih
    refine ⟨p*3,z*(1+3^(k+1)*z+3^k*z*(3^(k+1)*z)),by omega,?_⟩
    rw [pow_mul,e]
    simp only [pow_succ]
    ring

theorem cofinal_retention (limit : ℕ) : ∃ w, limit < buyer w ∧ S (buyer w) := by
  obtain ⟨p,z,hp,period⟩ := three_period 89
  have fixed (w : ℕ) : shortcutStep^[27] (sourceB w) = 8132344596841651541223925852330024981725751 + 8727963568087712425891397479476727340041449 * w := by
    rw [affine 27 _ _ _ (by decide)]
    rfl
  have prefix_ok (w : ℕ) (_ : 0 ≤ w) (i : ℕ) (hi : i ≤ 27) :
      sourceB w ≤ shortcutStep^[i] (sourceB w) := by
    have checks : ∀ j : Fin 28, 2^j.val ∣ 3023710602397969887752920946936012391579648 ∧
        2817364713772694777716760527707143179075567 ≤ shortcutStep^[j.val] 2817364713772694777716760527707143179075567 ∧
        3023710602397969887752920946936012391579648 ≤ shortcutSlope j.val 2817364713772694777716760527707143179075567 * (3023710602397969887752920946936012391579648 / 2^j.val) := by decide +kernel
    obtain ⟨dvd,head,slope⟩ := checks ⟨i,by omega⟩
    rw [affine i _ _ _ dvd]
    exact Nat.add_le_add head (Nat.mul_le_mul_right w slope)
  obtain ⟨w,big,survives⟩ := TriplingBinarySurvivalRays.infinitely_many
    (v := 8727963568087712425891397479476727340041449) (by decide) hp period fixed prefix_ok (limit+1)
  refine ⟨w,by unfold buyer; omega,?_⟩
  let t := 2830589226639554777637884725143011326 + 3037903688430316325626246771854114816 * w
  have eq : parent issuer t = buyer w := (original_addresses w).1.symm
  have e : source issuer t = sourceB w := by
    change 1990639 + 995328 * (2830589226639554777637884725143011326 + 3037903688430316325626246771854114816 * w) = _
    unfold sourceB; omega
  rw [←eq]
  apply TriplingOneFamilySparseRequests.sparse_of_request issuer_mem (by decide)
  · rw [eq]; unfold buyer; omega
  · rw [e]
    exact clean_of_above _ _ _ survives

end CollatzConjecture.OneFamilyN2CrossedPurchase

import Collatz.Community.Ledger.TriplingDelayedTwentyOneVisitor
import Collatz.Community.Ledger.SymmetricShare

/-! A positive share of actual sparse parents has a five-step paid visitor. -/
namespace CollatzConjecture.DelayedVisitorShare
open Function Finset FullHorizonOccupancy FullHorizonShare TriplingOneFamilySparseRequests
open private excludes_two from Collatz.Community.Ledger.TriplingDelayedTwentyOneVisitor
open private step_odd from Collatz.Community.Ledger.TriplingSynchronizedCollateralReturn
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

private abbrev J : ℕ := 19495709428958276305992402405327542042984777424609913
private abbrev N : ℕ := 22459057262159934304503247570937328433518463593150619815
private abbrev M : ℕ := 2^187*9

private theorem paid_ray (v : ℕ) : DelayedTwentyOneVisitor.Paid (2*(J+2^180*v)) := by
  apply DelayedTwentyOneVisitor.paid_of_phase (r:=55) (w:=564297538583113240690263349307153+2187*2^104*v)
    (t:=4853528860914492603984904875+3^55*2187*v) (by decide) (by positivity)
  · norm_num [J] <;> ring
  · norm_num <;> ring

private theorem forced : ∀ i, i≤187 → 2^i≤ shortcutSlope i N := by
  have h : ∀ i : Fin 188, 2^i.val≤ shortcutSlope i.val N := by decide +kernel
  exact fun i hi => h ⟨i,by omega⟩

private theorem ray_of_mem {n : ℕ} (large : N≤n) (res : Nat.ModEq M n N) :
    ∃ v, n=N+M*v := by
  have nr : N%M=N := by decide +kernel
  change n%M=N%M at res
  refine ⟨n/M,(Nat.mod_add_div n M).symm.trans ?_⟩
  rw [res,nr]

private theorem row {v n : ℕ} (hn : n=N+M*v) (live : Live n) :
    let k := 2*(J+2^180*v)
    let B := 10+144*k
    TriplingMersenneSupport.S B ∧
    ¬TriplingForwardEndpointResidual.forwardTest B (9*B-1) := by
  intro k B
  have ns : n=39+576*k := by rw [hn]; dsimp only [k]; norm_num [N,M,J] <;> ring
  have bn : n=4*B-1 := by dsimp only [B]; omega
  have kp : 0<k := by dsimp only [k,J]; positivity
  have src : source (⟨615,576,154,144⟩ : RequestRay) (k-1)=n := by
    change 615+576*(k-1)=n; omega
  have par : parent (⟨615,576,154,144⟩ : RequestRay) (k-1)=B := by
    change 154+144*(k-1)=10+144*k; omega
  constructor
  · change sparse Nat.size TriplingMersenneSupport.paperRequests B=true
    rw [sparse_size_eq_log2,←par]
    apply sparse_of_request SparseShare.row_zero_mem (by decide)
    · rw [par]; change (10+144*k)%144=10; omega
    · rw [src]; exact (live_iff_drops live.1).mp live
  · rintro ⟨i,hi,pos,fee⟩
    have bp : B≠0 := by dsimp only [B]; omega
    have logtwo : 2≤B.log2 := (Nat.le_log2 bp).mpr (by dsimp only [B]; omega)
    have powle := Nat.log2_self_le bp
    have four : 4 ∣ 2^B.log2 := Nat.pow_dvd_pow 2 logtwo
    have ne : 2^B.log2≠B := by
      intro eq; rw [eq] at four; dsimp only [B] at four; omega
    have more : 2^(B.log2+2)≤n := by rw [pow_add]; omega
    have logn := (Nat.le_log2 live.1.ne').mpr more
    have head : shortcutStep^[2] n=9*B-1 := by
      change shortcutStep (shortcutStep n)=_
      rw [show n=2*(19+288*k)+1 by omega,step_odd,
        show 3*(19+288*k)+2=2*(29+432*k)+1 by omega,step_odd]
      dsimp only [B]; omega
    have high := live.2 (i+2) (by omega)
    rw [iterate_add_apply,head] at high
    omega

noncomputable def counted (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X+1)).filter fun k =>
    let B := 10+144*k
    B≤X ∧ TriplingMersenneSupport.S B ∧ DelayedTwentyOneVisitor.Paid k ∧
    ¬TwentyOneVisitor.Paid k ∧ ¬SynchronizedCollateral.ClockTwoPaid k ∧
    ¬TriplingForwardEndpointResidual.forwardTest B (9*B-1)

private theorem window_count (m X : ℕ) (hx : 2^(m+201)≤X) :
    tot dyadicBarrier m ≤ 4*(counted X).card := by
  classical
  have h := class_window_lower N 187 9 5 8 m (by decide) forced
    (by decide +kernel) (by decide)
  apply h.trans
  apply Nat.mul_le_mul_left
  let W := (Finset.Ico (N+2^187*(9*2^(m+8+1))) (N+2^187*(9*(2*2^(m+8+1))))).filter
    (fun n => Nat.ModEq M n N ∧ Live n)
  have facts (n : ℕ) (mem : n∈W) : ∃ v, n=N+M*v ∧ n≤X ∧ Live n := by
    obtain ⟨hI,hm,hl⟩ := Finset.mem_filter.mp mem
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hI
    obtain ⟨v,hv⟩ := ray_of_mem (by omega) hm
    refine ⟨v,hv,?_,hl⟩
    have hp : 0<(2:ℕ)^m := by positivity
    rw [pow_add (2:ℕ) m 201] at hx
    rw [pow_succ (2:ℕ) (m+8), pow_add (2:ℕ) m 8] at up
    norm_num [N] at up hx
    omega
  apply Finset.card_le_card_of_injOn (fun n => (n-39)/576)
  · intro n hn
    obtain ⟨v,hv,nle,hl⟩ := facts n hn
    let k := 2*(J+2^180*v)
    have en : n=39+576*k := by rw [hv]; dsimp only [k]; norm_num [N,M,J] <;> ring
    have ix : (n-39)/576=k := by omega
    have r := row hv hl
    have ex := excludes_two (J+2^180*v)
    change (n-39)/576 ∈ counted X
    rw [ix]
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega),by omega,r.1,paid_ray v,ex.1,ex.2,r.2⟩
  · intro a ha b hb eq
    obtain ⟨v,hv,_,_⟩ := facts a ha
    obtain ⟨w,hw,_,_⟩ := facts b hb
    change (a-39)/576=(b-39)/576 at eq
    norm_num [N,M] at hv hw
    omega

/-- At every cutoff from 2^201 onward the five-step certificate buys a positive share
of the actual sparse parents. Both preceding long-run certificates and the upper
forward test fail throughout the counted set. -/
theorem positive_share (X : ℕ) (hX : 2^201≤X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^206*(counted X).card := by
  classical
  have nx : X≠0 := by omega
  have logx : 201≤X.log2 := (Nat.le_log2 nx).mpr hX
  let m := X.log2-201
  have he : m+201=X.log2 := by dsimp only [m]; omega
  have lim : 2^(m+201)≤X := he ▸ Nat.log2_self_le nx
  have w := window_count m X lim
  have count := SymmetricShare.sparse_le_tot X (by omega)
  have mult := tot_add_le dyadicBarrier m 206
  rw [show m+206=X.log2+5 by omega] at mult
  calc
    _ ≤ 18822*(6*(2^206*(4*(counted X).card))) :=
      count.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (mult.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

#print axioms positive_share
end CollatzConjecture.DelayedVisitorShare

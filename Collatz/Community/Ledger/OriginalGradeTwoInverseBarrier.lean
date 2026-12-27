import Collatz.Community.Ledger.OriginalSignedWallGradeTwoNineteen
import Collatz.Community.Ledger.OriginalElasticInversePair
import Collatz.Community.Ledger.DeepMersenneMixedPurchase

/-! # An inverse-word obstruction in both grade-two sectors

Near a positive ternary center, an affordable inverse word gives an actual
positive ancestor at the center. For centers one and nineteen the old
small admissible ancestors reach neither original arm. Both centers occur
at genuine ends of the two descent runs. A cheaper original rank can
still come from a larger sparse child.
-/
namespace CollatzConjecture.OriginalGradeTwoInverseBarrier

open Function
open TriplingPhysicalBitHorizonWords (Route odds offset itinerary route_iff)
open TriplingInverseWordFirstAddress (Address address_iff_source positive_source)
open OriginalSinglePairReduction (upper)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallIterationTariff (tariff)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
open private cost from Collatz.Community.Ledger.OriginalSignedWallExitIteration
open private unit from Collatz.Community.Ledger.OriginalSignedWallGradeTwoNineteen
local notation "T" => shortcutStep

/-- Transfer a word to a smaller, positive target with the same low ternary
digits. Its source preserves admission modulo nine and obeys a real size bound. -/
theorem pull {N a t c : ℕ} {w : List Bool} (ap : 0<a) (size : a≤t)
    (phase : t ≡ a [MOD 3^(N+2)]) (cp : 0<c) (path : Route w c t) (budget : odds w≤N) :
    ∃ v, 0<v ∧ Route w v a ∧ c ≡ v [MOD 9] ∧ t*v≤a*c := by
  have fine := phase.of_dvd (pow_dvd_pow 3 (by omega : odds w+2≤N+2))
  have small := fine.of_dvd (pow_dvd_pow 3 (by omega : odds w≤odds w+2))
  have addr := (address_iff_source w (ap.trans_le size)).mpr ⟨c,cp,path⟩
  have atCenter : Address w a := by
    unfold Address at addr ⊢
    exact (small.mul_left (2^w.length)).symm.trans addr
  obtain ⟨v,vp,center⟩:=positive_source w ap atCenter
  have pc:=(route_iff w c t).mp path
  have pv:=(route_iff w v a).mp center
  have both:=fine.mul_left (2^w.length)
  rw [pc,pv,show 3^(odds w+2)=3^(odds w)*9 by rw [pow_add];norm_num] at both
  have tern : c ≡ v [MOD 9] := Nat.ModEq.mul_left_cancel' (by positivity : 3^(odds w)≠0)
    (Nat.ModEq.add_right_cancel' (offset w) both)
  have off := Nat.mul_le_mul_right (offset w) size
  have scaled : 3^(odds w)*(t*v)≤3^(odds w)*(a*c) := by
    nlinarith only [congrArg (t*·) pv,congrArg (a*·) pc,off]
  exact ⟨v,vp,center,tern,Nat.le_of_mul_le_mul_left scaled (by positivity)⟩

private theorem upper_phase {m b y : ℕ} (bp : 0<b) (scope : b≤y)
    (phase : y ≡ b [MOD m]) : upper y ≡ upper b [MOD m] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [show upper y+1=9*y by unfold upper;omega,show upper b+1=9*b by unfold upper;omega]
  exact phase.mul_left 9

/-- A numerically smaller source on either arm transfers to a strictly
smaller admitted ancestor of the same arm at the given center. -/
theorem smaller_source {N b y c t : ℕ} {w : List Bool} (bp : 0<b) (scope : b≤y)
    (phase : y ≡ b [MOD 3^(N+2)]) (cp : 0<c) (admitted : c%9=1) (cheaper : c<y)
    (arm : t=y ∨ t=upper y) (path : Route w c t) (budget : odds w≤N) :
    ∃ v, 0<v ∧ v%9=1 ∧ v<b ∧ (Route w v b ∨ Route w v (upper b)) := by
  have transfer {a q : ℕ} (positive : 0<a) (large : a≤q) (address : q ≡ a [MOD 3^(N+2)])
      (ratio : a*y≤q*b) (route : Route w c q) :
      ∃ v, 0<v ∧ v%9=1 ∧ v<b ∧ Route w v a := by
    obtain ⟨v,vp,center,tern,bound⟩:=pull positive large address cp route budget
    have small : v<b := by
      by_contra! high
      have highCost:=(Nat.mul_le_mul_left q high).trans bound
      have less:=Nat.mul_lt_mul_of_pos_left cheaper positive
      omega
    exact ⟨v,vp,(show c%9=v%9 from tern) ▸ admitted,small,center⟩
  rcases arm with h|h
  · subst t
    obtain ⟨v,vp,ad,less,center⟩:=transfer bp scope phase (le_of_eq (Nat.mul_comm ..)) path
    exact ⟨v,vp,ad,less,.inl center⟩
  · subst t
    have bu : upper b+1=9*b := by unfold upper;omega
    have yu : upper y+1=9*y := by unfold upper;omega
    have ratio : upper b*y≤upper y*b := by
      nlinarith only [congrArg (·*y) bu,congrArg (·*b) yu,scope]
    obtain ⟨v,vp,ad,less,center⟩:=transfer (show 0<upper b by omega) (show upper b≤upper y by omega)
      (upper_phase bp scope phase) ratio path
    exact ⟨v,vp,ad,less,.inr center⟩

private theorem one_small (j : ℕ) : T^[j] 1≤2 := by
  have advance (x : ℕ) (small : x≤2) : T x≤2 := by interval_cases x <;> decide
  induction j with
  | zero => decide
  | succ j ih => rw [iterate_succ_apply'];exact advance _ ih

private theorem ten_small (j : ℕ) : T^[j] 10≤10 := by
  by_cases early : j≤4
  · interval_cases j <;> decide
  obtain ⟨i,eqn⟩:=Nat.exists_eq_add_of_le (show 5≤j by omega)
  rw [show j=i+5 by omega,iterate_add_apply,show T^[5] 10=1 by decide]
  exact (one_small i).trans (by decide)

/-- The two positive ternary centers have no strictly smaller admitted
ancestor of either original endpoint. Only the orbits of 1 and 10 enter
the proof, regardless of the proposed clock. -/
theorem centers {b v : ℕ} (sector : b=1 ∨ b=19) (vp : 0<v) (ad : v%9=1) (smaller : v<b) (j : ℕ) :
    T^[j] v≠b ∧ T^[j] v≠upper b := by
  rcases sector with h|h
  · omega
  · subst b
    have pair : v=1 ∨ v=10 := by omega
    have lo : T^[j] v≤10 := by
      rcases pair with h|h <;> subst v
      · exact (one_small j).trans (by decide)
      · exact ten_small j
    change T^[j] v≠19 ∧ T^[j] v≠170
    omega

/-- Any smaller admitted child reaching either actual, unadvanced
original parent endpoint must spend more than N odd moves, with no
restriction on the total number of steps or the other child arm. -/
theorem odd_cost {N b y c t : ℕ} {w : List Bool} (sector : b=1 ∨ b=19) (scope : b≤y)
    (phase : y ≡ b [MOD 3^(N+2)]) (cp : 0<c) (admitted : c%9=1) (cheaper : c<y)
    (arm : t=y ∨ t=upper y) (path : Route w c t) : N<odds w := by
  by_contra! budget
  have bp : 0<b := by omega
  obtain ⟨v,vp,ad,smaller,center⟩:=smaller_source bp scope phase cp admitted cheaper arm path budget
  have no:=centers sector vp ad smaller w.length
  rcases center with l|r
  · exact no.1 (itinerary l).1
  · exact no.2 (itinerary r).1

/-- The only possible original-rank saving within the odd budget is
a sparse child whose numerical size is at least the parent. -/
theorem rank_requires_sparse {N b y c t : ℕ} {w : List Bool} (sector : b=1 ∨ b=19)
    (scope : b≤y) (phase : y ≡ b [MOD 3^(N+2)]) (cp : 0<c) (admitted : c%9=1)
    (arm : t=y ∨ t=upper y) (path : Route w c t) (budget : odds w≤N) :
    y≤c ∧ (V c<V y → S c) := by
  have bound : y≤c := by
    by_contra! lower
    exact (odd_cost sector scope phase cp admitted lower arm path).not_ge budget
  refine ⟨bound,?_⟩
  intro fee
  by_contra no
  have full : V c=tariff*c := by
    unfold V TriplingOneFamilySparseRequests.rank
    exact ite_eq_right no
  rw [full] at fee
  exact (Nat.not_lt_of_ge ((rank_bounds y).2.trans (Nat.mul_le_mul_left tariff bound))) fee

private theorem grade_centers {b : ℕ} (sector : b=1 ∨ b=19) : OriginalSignedWallExitIteration.grade b=2 := by
  have low : 3^2∣OriginalSignedWallExitIteration.centered b := by rcases sector with rfl|rfl <;> decide +kernel
  have high : ¬3^3∣OriginalSignedWallExitIteration.centered b := by rcases sector with rfl|rfl <;> decide +kernel
  have := (cost b 2).mp low
  have := mt (cost b 3).mpr high
  omega

private theorem value {x h : ℕ} (pos : 0<x) (low : 3^h∣x) (high : ¬3^(h+1)∣x) :
    x.factorization 3=h := by
  have cost (n : ℕ) : 3^n∣x ↔ n≤x.factorization 3 :=
    (by decide : Nat.Prime 3).pow_dvd_iff_le_factorization pos.ne'
  have lo:=(cost h).mp low
  have hi:=mt (cost (h+1)).mpr high
  omega

/-- The ternary valuation selecting the respective previous rule stays
exactly three or four throughout these two fixed neighborhoods. -/
theorem shallow {b y : ℕ} (sector : b=1 ∨ b=19) (phase : y ≡ b [MOD 243]) :
    if b=1 then (32*y-5).factorization 3=3 else (512*y-89).factorization 3=4 := by
  rcases sector with rfl|rfl
  · change y%243=1 at phase
    change (32*y-5).factorization 3=3
    exact value (by omega) (by change 27∣32*y-5;omega) (by change ¬81∣32*y-5;omega)
  · change y%243=19 at phase
    change (512*y-89).factorization 3=4
    exact value (by omega) (by change 81∣512*y-89;omega) (by change ¬243∣512*y-89;omega)

/-- Neither of the earlier variable-height return families supplies
its required address on these two neighborhoods. -/
theorem previous_addresses_fail {b y : ℕ} (sector : b=1 ∨ b=19) (phase : y ≡ b [MOD 243]) :
    (∀ branch n, ¬OriginalElasticInversePair.Address branch n y) ∧
    (∀ h≥5, ¬OriginalSignedWallGradeTwoNineteen.Address h y) := by
  change y%243=b%243 at phase
  constructor
  · intro branch n addr
    have div : 81∣OriginalElasticInversePair.headMass branch := by cases branch <;> decide
    have zero : 3^n*OriginalElasticInversePair.headMass branch ≡ 0 [MOD 81] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right div _)
    have red : 2^n*(32*y) ≡ 2^n*5+3^n*OriginalElasticInversePair.headMass branch [MOD 81] :=
      addr.of_dvd (by change 3^4∣3^(n+13);exact pow_dvd_pow 3 (by omega))
    have down : 2^n*(32*y) ≡ 2^n*5 [MOD 81] :=
      red.trans (by simpa only [Nat.add_zero] using zero.add_left (2^n*5))
    have bad := Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 81 2).pow_right n) down
    change (32*y)%81=5 at bad
    rcases sector with rfl|rfl <;> omega
  · intro h long addr
    have bad : (512*y)%243=89 := (unit addr).of_dvd (pow_dvd_pow 3 long)
    rcases sector with rfl|rfl <;> omega

/-- Both obstructed neighborhoods occur at genuinely realized terminals
of arbitrary earlier run lengths and with arbitrary outer meeting delay. -/
theorem cofinal (d k r N delay L b : ℕ) (deep : 244≤d) (sector : b=1 ∨ b=19) :
    ∃ w>L, Odd w ∧ ∃ B C Z Y, L<B ∧ ExactChain d k w B C Z ∧ Apart B delay ∧
      TerminalRun r Z Y ∧ L<Y ∧ Y ≡ b [MOD 3^(N+5)] ∧
      ∀ {c t : ℕ} {word : List Bool}, 0<c → c%9=1 → (t=Y ∨ t=upper Y) →
        Route word c t → odds word≤N → Y≤c ∧ (V c<V Y → S c) := by
  obtain ⟨w,wp,odd,B,C,Z,Y,bLarge,chain,apart,tail,yLarge,out⟩:=
    OriginalSignedWallExitTerminalClass.cofinal_final d k r (N+5) b delay (max L b) deep
      (by omega) (grade_centers sector)
  refine ⟨w,(le_max_left ..).trans_lt wp,odd,B,C,Z,Y,(le_max_left ..).trans_lt bLarge,
    chain,apart,tail,(le_max_left ..).trans_lt yLarge,out,?_⟩
  intro c t word cp ad side path budget
  exact rank_requires_sparse sector ((le_max_right ..).trans yLarge.le)
    (out.of_dvd (pow_dvd_pow 3 (by omega : N+2≤N+5))) cp ad side path budget

#print axioms smaller_source
#print axioms odd_cost
#print axioms rank_requires_sparse
#print axioms shallow
#print axioms previous_addresses_fail
#print axioms cofinal
end CollatzConjecture.OriginalGradeTwoInverseBarrier

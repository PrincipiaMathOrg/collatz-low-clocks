import Collatz.Community.Ledger.TriplingDelayedVisitorShare
import Collatz.Community.Ledger.SymmetricShare
import Collatz.Community.Ledger.TriplingForwardEndpointResidual

/-! Count the five-step paid parents left by all three preceding tests on B=(n+1)/4. -/
namespace CollatzConjecture.DelayedVisitorUpperBank
open Finset FullHorizonOccupancy FullHorizonShare TriplingForwardEndpointResidual
open private reverse_run_order from Collatz.Community.Ledger.TriplingLowerFirstReturnThreshold
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

def Bad (n : ℕ) := ∃ x : ℕ, 2*x=3*n+1 ∧ x ≡ 32 [MOD 3^9] ∧ wordTest x

private def Address (d n : ℕ) := ∃ x : ℕ, 2*x=3*n+1 ∧ 3^(d+2) ∣ 2^d*x+1

private theorem delay {d x : ℕ} (ph : x ≡ 32 [MOD 3^9]) (law : 3^(2*d+35) ∣ 2^d*x+1) :
    2184≤d := by
  have sm := (Nat.pow_dvd_pow 3 (by omega : 9≤2*d+35)).trans law
  have cg := ((ph.mul_left (2^d)).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr sm)
  have dv : 3^9 ∣ 2^(d+5)+1 := by
    simpa only [pow_add,show (2:ℕ)^5=32 by decide] using Nat.modEq_zero_iff_dvd.mp cg
  have tax := (reverse_run_order (by decide : 0<9) dv).2
  have cost := Nat.le_of_dvd (by omega : 0<d+5) tax
  norm_num at cost
  omega

private theorem address_unique {n m d : ℕ} (hn : Address d n) (hm : Address d m) :
    n ≡ m [MOD 3^(d+1)] := by
  obtain ⟨x,hx,dx⟩ := hn
  obtain ⟨y,hy,dy⟩ := hm
  have eq := (Nat.modEq_zero_iff_dvd.mpr dx).trans (Nat.modEq_zero_iff_dvd.mpr dy).symm
  have cop := ((by decide : Nat.Coprime 3 2).pow_left (d+2)).pow_right d
  have xy := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' 1 eq)
  have twice := xy.mul_left 2
  rw [hx,hy] at twice
  have scaled := Nat.ModEq.add_right_cancel' 1 twice
  apply Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ)≠0)
  rwa [←pow_succ'] 

/-- A bound for all upper words in one dyadic shell, using their minimum doubling count
and the number of viable parity words that can occur in a given ternary class. -/
theorem bad_shell (j : ℕ) [DecidablePred Live] [DecidablePred Bad] :
    ((Ico (2^j) (2^(j+1))).filter (fun n => Live n ∧ Bad n)).card ≤
      6*tot dyadicBarrier (j-3276)+2*(j+3) := by
  classical
  let S := Ico (2^j) (2^(j+1))
  let D := Ico 2184 (j+3)
  let A := fun d : ℕ => S.filter fun n => Live n ∧ Address d n
  have sub : (S.filter (fun n => Live n ∧ Bad n)) ⊆ D.biUnion A := by
    intro n hn
    obtain ⟨hs,hl,hbad⟩ := mem_filter.mp hn
    obtain ⟨x,shape,phase,paid⟩ := (hbad : Bad n)
    obtain ⟨d,cap,legal⟩ := paid
    have up := (mem_Ico.mp hs).2
    have bound : x+1<2^(j+3) := by rw [show j+3=(j+1)+2 by omega,pow_add]; omega
    have hd := (Nat.log2_lt (by omega : x+1≠0)).mpr bound
    refine mem_biUnion.mpr ⟨d,mem_Ico.mpr ⟨delay phase legal,by omega⟩,mem_filter.mpr ⟨hs,hl,x,shape,?_⟩⟩
    exact (Nat.pow_dvd_pow 3 (by omega : d+2≤2*d+35)).trans legal
  have term (d : ℕ) (hd : d∈D) : (A d).card ≤ tot dyadicBarrier (j-1092-d) := by
    by_cases emp : A d=∅
    · simp [emp]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr emp
    have one : A d ⊆ S.filter (fun n => Live n ∧ n ≡ x [MOD 3^(d+1)]) := by
      intro n hn
      obtain ⟨hs,hl,addr⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hs,hl,address_unique addr (mem_filter.mp hx).2.2⟩
    have ub := live_odd_modulus_ballot j (3^(d+1)) x
      ((by decide : Nat.Coprime 2 3).pow_right _) (by positivity)
    have bits := (Nat.le_log2 (by positivity : (3:ℕ)^(d+1)≠0)).mpr
      (SymmetricShare.three_pow_bits d (mem_Ico.mp hd).1)
    exact (card_le_card one).trans (ub.trans (totV_mono_le (by omega)))
  have sum := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum term))
  dsimp only [D] at sum
  rw [Finset.sum_Ico_eq_sum_range] at sum
  have shift := totV_shift_sum (j-1092) 2184 (j+3-2184)
  rw [show j-1092-2184=j-3276 by omega] at shift
  exact sum.trans (shift.trans (by omega))

#print axioms bad_shell
end CollatzConjecture.DelayedVisitorUpperBank

/-! The ternary phase ruling out inexpensive upper words can be imposed on a
subprogression of the same five-step family. Its live words still have positive share. -/
namespace CollatzConjecture.DelayedVisitorStrictShare
open Finset FullHorizonOccupancy FullHorizonShare TriplingOneFamilySparseRequests
open DelayedVisitorUpperBank TriplingForwardEndpointResidual
open private N M J row paid_ray forced from Collatz.Community.Ledger.TriplingDelayedVisitorShare
open private excludes_two from Collatz.Community.Ledger.TriplingDelayedTwentyOneVisitor
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

private abbrev A : ℕ := 833307714429844031333505549178388654066021203716193732206759
private abbrev Q : ℕ := 2^187*6561

private abbrev W (m : ℕ) [DecidablePred Live] : Finset ℕ :=
  (Ico (A+2^187*(6561*2^(m+25+1))) (A+2^187*(6561*(2*2^(m+25+1))))).filter
    (fun n => Nat.ModEq Q n A ∧ Live n)

private theorem lower (m : ℕ) [DecidablePred Live] : tot dyadicBarrier m ≤ 4*(W m).card := by
  have ph : Nat.ModEq (2^187) A N := by decide +kernel
  have pre (i : ℕ) (hi : i≤187) : 2^i ≤ shortcutSlope i A := by
    rw [slope_eq_of_modEq (ph.of_dvd (Nat.pow_dvd_pow 2 hi))]
    exact forced i hi
  exact class_window_lower A 187 6561 15 25 m (by decide) pre (by decide +kernel) (by decide)

private theorem span {m n : ℕ} [DecidablePred Live] (hn : n∈W m) :
    2^(m+225)≤n ∧ n<2^(m+227) := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp hn).1
  rw [pow_succ (2:ℕ) (m+25),pow_add (2:ℕ) m 25] at lo hi
  rw [pow_add (2:ℕ) m 225,pow_add (2:ℕ) m 227]
  have pos : 0<(2:ℕ)^m := by positivity
  norm_num [A] at lo hi ⊢
  omega

private theorem tax (m : ℕ) [DecidablePred Live] [DecidablePred Bad] :
    ((W m).filter Bad).card ≤ 12*tot dyadicBarrier (m+226-3276)+4*(m+229) := by
  let shell := fun i : ℕ => (Ico (2^i) (2^(i+1))).filter (fun n => Live n ∧ Bad n)
  have sub : (W m).filter Bad ⊆ shell (m+225) ∪ shell (m+226) := by
    intro n hn
    obtain ⟨hw,hb⟩ := mem_filter.mp hn
    have live := (mem_filter.mp hw).2.2
    obtain ⟨lo,up⟩ := span hw
    by_cases first : n<2^(m+226)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,first⟩,live,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,up⟩,live,hb⟩)
  have sum := (card_le_card sub).trans (card_union_le _ _)
  have l : (shell (m+225)).card ≤ 6*tot dyadicBarrier (m+225-3276)+2*(m+225+3) := bad_shell _
  have u : (shell (m+226)).card ≤ 6*tot dyadicBarrier (m+226-3276)+2*(m+226+3) := bad_shell _
  have mono : tot dyadicBarrier (m+225-3276)≤tot dyadicBarrier (m+226-3276) := totV_mono_le (by omega)
  omega

private theorem clean (m : ℕ) (hm : 3050≤ m) [DecidablePred Live] [DecidablePred Bad] :
    tot dyadicBarrier m ≤ 8*((W m).filter (fun n => ¬Bad n)).card := by
  have hC := lower m
  have hP := tax m
  have split : (W m).card ≤ ((W m).filter Bad).card+((W m).filter (fun n => ¬Bad n)).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro n hn
    by_cases h : Bad n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
  rw [show m+226-3276=m-3050 by omega] at hP
  have grow := totV_pow (m-3050) 9
  norm_num at grow
  have head : tot dyadicBarrier (m-3050+27) ≤ tot dyadicBarrier m := totV_mono_le (by omega)
  have linear := linear_le_two_pow (m/3) (by omega)
  have small := two_pow_le_totV (m/3)
  have last : tot dyadicBarrier (3*(m/3)) ≤ tot dyadicBarrier m := totV_mono_le (by omega)
  omega

noncomputable def recovered (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun k => 10+144*k≤X ∧ TriplingMersenneSupport.S (10+144*k) ∧
    TwentyOneVisitor.Remaining k ∧ DelayedTwentyOneVisitor.Paid k

private theorem count (m X : ℕ) (hm : 3050≤ m) (bound : 2^(m+227)≤X) :
    tot dyadicBarrier m ≤ 8*(recovered X).card := by
  classical
  apply (clean m hm).trans
  apply Nat.mul_le_mul_left
  have witness {n : ℕ} (h : n∈W m) : ∃ v, n=A+Q*v := by
    have res := (mem_filter.mp h).2.1
    change n%Q=A%Q at res
    rw [show A%Q=A by decide +kernel] at res
    refine ⟨n/Q,(Nat.mod_add_div n Q).symm.trans ?_⟩
    rw [res]
  apply card_le_card_of_injOn (fun n => (n-39)/576)
  · intro n hn
    obtain ⟨hw,hbad⟩ := mem_filter.mp hn
    obtain ⟨v,shape⟩ := witness hw
    let y := 472+729*v
    let k := 2*(J+2^180*y)
    let B := 10+144*k
    have rel : n=N+M*y := by rw [shape]; dsimp only [y]; norm_num [A,N,M,Q]; ring
    have en : n=39+576*k := by rw [rel]; dsimp only [k]; norm_num [N,M,J]; ring
    have ix : (n-39)/576=k := by omega
    change (n-39)/576∈recovered X
    rw [ix]
    have ls := row rel (mem_filter.mp hw).2.2
    have ex := excludes_two (J+2^180*y)
    have old : ¬good k := by
      intro g
      change (_ ∨ _) ∧ (forwardTest B (9*B-1) ∨ wordTest (6*B-1)) at g
      obtain f|b := g.2
      · exact ls.2 f
      · apply hbad
        refine ⟨6*B-1,by dsimp only [B]; omega,?_,b⟩
        change (6*B-1)%19683=32
        dsimp only [B,k,J,y]
        norm_num
        omega
    have nb := (span hw).2.le.trans bound
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,ls.1,⟨⟨old,ex.2⟩,ex.1⟩,paid_ray y⟩
  · intro a ha b hb eq
    obtain ⟨v,hv⟩ := witness (mem_filter.mp ha).1
    obtain ⟨w,hw⟩ := witness (mem_filter.mp hb).1
    change (a-39)/576=(b-39)/576 at eq
    norm_num [A,Q] at hv hw
    omega

/-- At every large cutoff a positive fraction of the entire original sparse set is
recovered strictly beyond the two-step visitor and its preceding tests. -/
theorem strict_positive_share (X : ℕ) (hX : 2^3277≤X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*48*2^232*(recovered X).card := by
  classical
  have nx : X≠0 := (lt_of_lt_of_le (by positivity : 0<(2:ℕ)^3277) hX).ne'
  have logx : 3277≤X.log2 := (Nat.le_log2 nx).mpr hX
  let m := X.log2-227
  have em : m+227=X.log2 := by dsimp only [m]; omega
  have hm : 3050≤ m := by dsimp only [m]; omega
  have hx : 2^(m+227)≤X := em ▸ Nat.log2_self_le nx
  have w := count m X hm hx
  have s := SymmetricShare.sparse_le_tot X ((by decide +kernel : 51208120046≤2^3277).trans hX)
  have mult := tot_add_le dyadicBarrier m 232
  rw [show m+232=X.log2+5 by omega] at mult
  calc
    _ ≤ 18822*(6*(2^232*(8*(recovered X).card))) :=
      s.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (mult.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

#print axioms strict_positive_share
end CollatzConjecture.DelayedVisitorStrictShare

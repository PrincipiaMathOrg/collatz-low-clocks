import Collatz.Community.Ledger.Row314SingleFailure

/-!
An ordinary collision tests the minimum of the joint colour before
any comparison is bought. Apply an eight-step collision after a climb
to a subprogression of the actual Mersenne sources. No block is assumed
to exist. The two arms of its requested parent are a different pair.
-/

namespace CollatzConjecture.Row314PairedMinimum
open Function
open Row314RequestedHead (Here Colour)
open Row314CriticalTransfer (Inv)
open TriplingMersenneArithmetic (exponent parentIndex)
open TriplingMersenneSupport (paperRequests mersenneRay S)
open TriplingOneFamilySparseRequests (source parent drops)
local notation "T" => shortcutStep

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem along {P : ℕ → Prop} (inv : Inv P) (a i : ℕ) :
    P a ↔ P (T^[i] a) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact ih.trans (inv _)

/-- The three allowances can all be ignored for an ordinary contact. -/
theorem colour_of_clocks (h j c : ℕ) {m z i k : ℕ} (hit : T^[i] m = T^[k] z) :
    Colour h j c m z := by
  intro P inv _ _
  rw [along inv m i,along inv z k,hit]

private theorem climb (e a : ℕ) (ha : 0<a) :
    T^[e] (2^e*a-1) = 3^e*a-1 := by
  induction e generalizing a with
  | zero => simp
  | succ e ih =>
    have grow : 2^(e+1)*a = 2*(2^e*a) := by rw [pow_succ]; ring
    have hv : 0<2^e*a := by positivity
    have first : T (2^(e+1)*a-1) = 2^e*(3*a)-1 := by
      rw [grow,show 2^e*(3*a)=3*(2^e*a) by ring]
      have ne : ¬ Even (2*(2^e*a)-1) := by rintro ⟨v,hv'⟩; omega
      rw [shortcutStep,if_neg ne]
      omega
    rw [iterate_succ_apply,first,ih (3*a) (by positivity),pow_succ,Nat.mul_assoc]

/-- The branch from OriginalPostTowerWordPairs.eight_iff (Fable).
Replay the two affine clocks here to keep only the paired imports.
The smaller top is 0 mod 4, outside the two-step fork. -/
theorem post_eight (t : ℕ) : T^[8] (554+768*t) = T^[8] (184+256*t) := by
  rw [show 554+768*t=554+2^8*(3*t) by omega,
    show 184+256*t=184+2^8*t by omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show T^[8] 554=20 by decide,show T^[8] 184=20 by decide,
    show shortcutSlope 8 554=9 by decide,show shortcutSlope 8 184=27 by decide]
  omega

theorem clocks {e a : ℕ} (ha : 0<a) (phase : 3^e*a%256=185) :
    T^[8+(e+1)] (2^(e+1)*a-1) = T^[8+e] (2^e*a-1) := by
  let t := (3^e*a)/256
  have lt : 3^e*a-1=184+256*t := by unfold t; omega
  have rt : 3^(e+1)*a-1=554+768*t := by
    rw [show 3^(e+1)*a=3*(3^e*a) by rw [pow_succ]; ring]
    unfold t
    omega
  rw [iterate_add_apply T 8 (e+1),iterate_add_apply T 8 e,
    climb (e+1) a ha,climb e a ha,rt,lt]
  exact post_eight t

/-- A phase at any observed value gives a lower bound on the
companion, under the exact three-price minimum assumption. -/
theorem obstruction {h j c m i e a : ℕ} (x : Here h j c m)
    (ha : 0<a) (phase : 3^e*a%256=185) (pos : 1<2^e*a)
    (at_time : T^[i] m=2^(e+1)*a-1) : m≤2^e*a-1 := by
  have meet : T^[(8+(e+1))+i] m = T^[8+e] (2^e*a-1) := by
    rw [iterate_add_apply,at_time]
    exact clocks ha phase
  exact x.cut.least _ (by omega) (colour_of_clocks h j c meet)

def idx (t : ℕ) := 19+32*t
def J (t : ℕ) := exponent (idx t)
def start (t : ℕ) := 2^(J t)-1
def partner (t : ℕ) := 2^(J t-1)-1

theorem index_eq (t : ℕ) : J t=83359+139968*t := by
  unfold J exponent idx
  omega

theorem phase_at (t : ℕ) : 3^(J t-1)%256=185 := by
  have base : 3^30 ≡ 185 [MOD 256] := by decide
  have period : 3^64 ≡ 1 [MOD 256] := by decide
  have e : J t-1=30+64*(1302+2187*t) := by rw [index_eq]; omega
  have h : 3^(J t-1) ≡ 185 [MOD 256] := by
    rw [e,pow_add,pow_mul]
    simpa only [one_pow,Nat.mul_one] using base.mul (period.pow (1302+2187*t))
  change 3^(J t-1)%256=185%256 at h
  exact h

theorem joint_clocks (t : ℕ) :
    T^[8+J t] (start t) = T^[8+(J t-1)] (partner t) := by
  have eq : J t-1+1=J t := by rw [index_eq]; omega
  have hp : 3^(J t-1)*1%256=185 := by rw [Nat.mul_one,phase_at]
  have meet := clocks Nat.one_pos hp
  rw [eq,Nat.mul_one,Nat.mul_one] at meet
  exact meet

/-- The source really is on a listed request, the declared parent
is sparse, and the source passes the entire bit-length test. -/
theorem incidence (t : ℕ) :
    mersenneRay ∈ paperRequests ∧
    (∃ v, source mersenneRay v=start t ∧
          parent mersenneRay v=10+144*parentIndex (idx t)) ∧
    S (10+144*parentIndex (idx t)) ∧
    drops (start t) (start t).size (start t)=false := by
  refine ⟨List.mem_of_getElem? TriplingMersenneSupport.request_at_one,?_,
    TriplingMersenneSupport.in_sparse _,TriplingMersenneSurvival.survives _⟩
  obtain ⟨v,slope,num⟩ := TriplingMersenneArithmetic.request_coordinates (idx t)
  refine ⟨v,?_,?_⟩
  · exact num.symm
  change 136522+73728*v=10+144*parentIndex (idx t)
  omega

/-- This witness works for every choice of the three buyers. Neither Pair nor
Here is needed to establish membership in the joint colour. -/
theorem escape (h j c t : ℕ) :
    0<partner t ∧ partner t<start t ∧ Colour h j c (start t) (partner t) := by
  have eq : 2^(J t)=2^(J t-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1≤J t by rw [index_eq]; omega)]
  have hp : 1<(2:ℕ)^(J t-1) := one_lt_pow' (by decide) (by rw [index_eq]; omega)
  refine ⟨?_,?_,colour_of_clocks h j c (joint_clocks t)⟩
  · unfold partner
    omega
  · unfold partner start
    omega

theorem no_block (h j c t : ℕ) : ¬Here h j c (start t) := by
  intro x
  obtain ⟨pos,lt,hit⟩ := escape h j c t
  exact (not_le_of_gt lt) (x.cut.least _ pos hit)


open Row314CriticalTransfer (Valid Active Distinct)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314CriticalOriginal (old)
open Row314RequestedPromotion (weight)
open Row314ResidualBuyerRank (rank)
open OneFamilyChainEndToEnd (V)

private theorem strict_cost {P : ℕ → Prop} {W : ℕ → ℕ} {b d : ℕ}
    (inv : Inv P) (dist : Distinct W) (vb : Valid b) (vd : Valid d)
    (low : Below W P b) (fb : ¬Q P b) (fd : ¬Q P d) (ne : b≠d) :
    W b < W d := by
  apply lt_of_not_ge
  intro le
  have lo : Below W P d :=
    fun a ap au fee => low a ap au (fee.trans_le le)
  have eq : W b = W d := le_antisymm
    (le_of_not_gt (fun less => fd (low d vd.1 vd.2 less))) le
  exact ne (dist ⟨vb,P,inv,low,fb⟩ ⟨vd,P,inv,lo,fd⟩ eq)

/-- A different boundary edge must be strictly more expensive at each
of the actual prices. Transport a failed implication at the same label
before comparing at the residual buyer rank. -/
theorem prices {h j c m d : ℕ} (x : Here h j c m) (vd : Valid d)
    (fd : ¬Q (Colour h j c m) d) :
    let b := Row314CommonRank.parent h
    let y := Row314CommonRank.parent j
    (b≠d → old b < old d ∧ rank b < rank d) ∧
    (y≠d → weight y < weight d) ∧ (c≠d → c < V d) := by
  obtain ⟨inv,u,w,v,fb,fy,fc⟩ := x.budgets
  refine ⟨fun ne => ⟨strict_cost inv Row314CriticalOriginal.original_distinct x.old.first vd u fb fd ne,
    ?_⟩,strict_cost inv Row314RequestedExchange.separated x.old.second vd w fy fd,?_⟩
  · have lo : Below rank (Colour h j c m) (Row314CommonRank.parent h) := by
      by_contra no
      exact fb ((Row314CriticalHead.step inv _).mpr (fun l => (no l).elim) u)
    apply lt_of_not_ge
    intro le
    have lo' : Below rank (Colour h j c m) d :=
      fun a ap au fee => lo a ap au (fee.trans_le le)
    exact ne (Row314SingleFailure.unique (b:=Row314CommonRank.parent h) (c:=d)
      inv ⟨x.old.first,lo,fb⟩ ⟨vd,lo',fd⟩)
  · intro ne
    have lt := strict_cost inv Row314SparseIntersection.sparse_distinct x.last.second vd v fc fd ne
    rwa [x.sparse.2] at lt

#print axioms prices

#print axioms clocks
#print axioms obstruction
#print axioms joint_clocks
#print axioms incidence
#print axioms escape
#print axioms no_block

end CollatzConjecture.Row314PairedMinimum

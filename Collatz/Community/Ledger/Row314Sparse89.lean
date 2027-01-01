import Collatz.Community.Ledger.Row314SparseTransport
import Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

namespace CollatzConjecture.Row314Sparse89
open Row314SparseTransport (Safe Relay Transfer Meet Old)
open TriplingMersenneSupport (S)
open OneFamilyRetainedSource (live)
open SparseReversePaid (Paid)
open OneFamilyChainEndToEnd (V)
open private affine_run Prefix prefix_ge from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

abbrev B (t : ℕ) := 22687642+185752092672*t
abbrev C (t : ℕ) := 9442522+77309411328*t
abbrev U (t : ℕ) := 90750567+743008370688*t
abbrev D (t : ℕ) := 76570791+626913312768*t
abbrev H (t : ℕ) := 37770087+309237645312*t

theorem low (t : ℕ) : shortcutStep^[20] (B t)=shortcutStep^[33] (C t) := by
  unfold B C
  rw [affine_run 20 22687642 185752092672 t (by decide),
      affine_run 33 9442522 77309411328 t (by decide),
      show shortcutStep^[20] 22687642=shortcutStep^[33] 9442522 by decide +kernel,
      show shortcutSlope 20 22687642*(185752092672/2^20)=
        shortcutSlope 33 9442522*(77309411328/2^33) by decide +kernel]

theorem high (t : ℕ) : 9*B t-1=shortcutStep^[13] (9*C t-1) := by
  rw [show 9*C t-1=84982697+695784701952*t by unfold C; omega,
      affine_run 13 84982697 695784701952 t (by decide),
      show shortcutStep^[13] 84982697=204188777 by decide +kernel,
      show shortcutSlope 13 84982697*(695784701952/2^13)=1671768834048 by decide +kernel]
  unfold B
  omega

theorem before (t : ℕ) : Safe (H t) (H t) 23 := by
  have cert : Prefix 23 37770087 309237645312 := by unfold Prefix; decide +kernel
  exact fun i le _ => prefix_ge cert t i le

theorem shared (t : ℕ) :
    shortcutStep^[23] (H t)=shortcutStep^[10] (U t) ∧
    shortcutStep^[23] (H t)=shortcutStep^[5] (D t) := by
  unfold H U D
  rw [affine_run 23 37770087 309237645312 t (by decide),
      affine_run 10 90750567 743008370688 t (by decide),
      affine_run 5 76570791 626913312768 t (by decide),
      show shortcutStep^[23] 37770087=193819817 by decide +kernel,
      show shortcutStep^[10] 90750567=193819817 by decide +kernel,
      show shortcutStep^[5] 76570791=193819817 by decide +kernel,
      show shortcutSlope 23 37770087*(309237645312/2^23)=1586874322944 by decide +kernel,
      show shortcutSlope 10 90750567*(743008370688/2^10)=1586874322944 by decide +kernel,
      show shortcutSlope 5 76570791*(626913312768/2^5)=1586874322944 by decide +kernel]
  exact ⟨rfl,rfl⟩

theorem relays (t : ℕ) : Relay (U t) (H t) ∧ Relay (D t) (H t) :=
  ⟨⟨by unfold U H; omega,23,10,by decide,before t,(shared t).1⟩,
   ⟨by unfold D H; omega,23,5,by decide,before t,(shared t).2⟩⟩

variable {t : ℕ}

theorem buyer (life : live (U t)) : S (B t) := by
  have addr : B t=154+144*(157552+1289945088*t) := by unfold B; omega
  rw [addr]
  apply Row314SparseTransport.support
  rw [←addr,show 4*B t-1=U t by unfold B U; omega]
  exact life

theorem helper (life : live (U t) ∨ live (D t)) : S (C t) := by
  have addr : C t=154+144*(65572+536870912*t) := by unfold C; omega
  rw [addr]
  apply Row314SparseTransport.support
  rw [←addr,show 4*C t-1=H t by unfold C H; omega]
  exact life.elim (relays t).1.preserve (relays t).2.preserve

theorem transfer (life : S (B t) → live (U t) ∨ live (D t)) : Transfer (B t) (C t) :=
  ⟨by unfold C B; omega,⟨by unfold B; omega,by unfold B; omega⟩,
    fun s => helper (life s),⟨20,33,low t⟩,⟨0,13,high t⟩⟩

theorem at_live (life : live (U t)) :
    S (B t) ∧ S (C t) ∧ V (C t)<V (B t) ∧ Paid (B t) := by
  have sub := transfer (t:=t) (fun _ => .inl life)
  have s := buyer life
  exact ⟨s,(sub.price s).1,(sub.price s).2,sub.paid⟩

/-- A bounded forward certificate excludes all possible earlier inverse
witnesses. All values after the tested prefix stay in {0,1,2}. -/
private def bounded : ℕ → ℕ → Bool
  | 0,x => decide (x≤2)
  | f+1,x => decide (x<22687642) && bounded f (shortcutStep x)

private theorem tiny {x : ℕ} (le : x≤2) (i : ℕ) : shortcutStep^[i] x≤2 := by
  induction i with
  | zero => exact le
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h : ∀ z : Fin 3, shortcutStep z.val≤2 := by decide +kernel
    exact h ⟨shortcutStep^[i] x,by omega⟩

private theorem small (f x : ℕ) (ok : bounded f x=true) (i : ℕ) :
    shortcutStep^[i] x<22687642 := by
  induction f generalizing x i with
  | zero =>
    have bound : x≤2 := of_decide_eq_true ok
    have := tiny bound i
    omega
  | succ f ih =>
    simp only [bounded,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    cases i with
    | zero => exact ok.1
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih _ ok.2 i

private theorem test : ∀ x : Fin 116, bounded 100 x.val=true := by decide +kernel

theorem excluded (x i : ℕ) (fee : 196609*x<B 0) :
    shortcutStep^[i] x < B 0 := by
  change 196609*x<22687642 at fee
  exact small 100 x (test ⟨x,by omega⟩) i

theorem seed : live (U 0) ∧ live (D 0) := by
  unfold live
  decide +kernel

theorem old : Old (B 0) := by
  refine ⟨by decide,buyer seed.1,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨x,y,i,j,xp,yp,l,r,fee⟩
    have f := (Nat.mul_le_mul_left 196609 (le_max_left x y)).trans_lt fee
    exact (ne_of_lt (excluded x i f)) l
  · rintro ⟨_,_,y,g,_,fee,h⟩
    have lt := excluded y g fee
    rw [h] at lt
    exact (by decide : ¬(9*B 0-1<B 0)) lt
  · rintro ⟨v,h,_⟩
    unfold B SparseGate881.B SparseGate881.k SparseReverseBlocks.buyer at h
    omega
  · rintro ⟨l,q,w,v,h,_⟩
    unfold B SparseMixedGate.B SparseReverseBlocks.buyer at h
    omega
  · rintro ⟨k,p,q,w,v,h,_,_,⟨z,hz⟩⟩
    unfold B SparseReverseBlocks.buyer at h
    unfold SparseReverseBlocks.tower at hz
    omega
  rintro ⟨k,d,q,z,w,v,h,_,_,⟨m,hm⟩⟩
  unfold B SparseReverseBlocks.buyer at h
  unfold SparseReverseBlocks.tower at hm
  omega

theorem strict : ∃ b c, Old b ∧ Transfer b c ∧ S c ∧ V c<V b ∧ Paid b := by
  have r := transfer (t:=0) (fun _ => .inl seed.1)
  obtain ⟨s,lt⟩ := r.price old.2.1
  exact ⟨B 0,C 0,old,r,s,lt,r.paid⟩

#print axioms low
#print axioms high
#print axioms relays
#print axioms transfer
#print axioms at_live
#print axioms excluded
#print axioms seed
#print axioms old
#print axioms strict
end CollatzConjecture.Row314Sparse89

namespace CollatzConjecture.Row314Gate89
open Row314SparseTransport (Safe Relay Transfer Meet Old)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open TriplingMersenneSupport (S)
open OneFamilyRetainedSource (live ForwardPaid)
open SparseReversePaid (Paid)
open OneFamilyChainEndToEnd (V label_iterate)
open ThreeLowPairRank (Q)
open private affine_run Prefix prefix_ge from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

abbrev B (v : ℕ) := 12826+2834352*v
abbrev C (v : ℕ) := 5338+1179648*v
abbrev X (v : ℕ) := 2405+531441*v
abbrev U (v : ℕ) := 51303+11337408*v
abbrev H (v : ℕ) := 21351+4718592*v

variable {v : ℕ} {P : ℕ → Prop}

theorem arms (v : ℕ) :
    shortcutStep^[4] (B v)=X v ∧ shortcutStep^[17] (C v)=3*X v+14 := by
  unfold B C X
  rw [affine_run 4 12826 2834352 v (by decide),
      affine_run 17 5338 1179648 v (by decide),
      show shortcutStep^[4] 12826=2405 by decide +kernel,
      show shortcutStep^[17] 5338=7229 by decide +kernel,
      show shortcutSlope 4 12826*(2834352/2^4)=531441 by decide +kernel,
      show shortcutSlope 17 5338*(1179648/2^17)=1594323 by decide +kernel]
  omega

theorem upper (v : ℕ) : shortcutStep^[13] (9*C v-1)=9*B v-1 := by
  rw [show 9*C v-1=48041+10616832*v by unfold C; omega,
      affine_run 13 48041 10616832 v (by decide),
      show shortcutStep^[13] 48041=115433 by decide +kernel,
      show shortcutSlope 13 48041*(10616832/2^13)=25509168 by decide +kernel]
  unfold B
  omega

theorem relay (v : ℕ) : Relay (U v) (H v) := by
  refine ⟨by unfold U H; omega,15,2,by decide,?_,?_⟩
  · have cert : Prefix 15 21351 4718592 := by unfold Prefix; decide +kernel
    exact fun i le _ => prefix_ge cert v i le
  unfold H U
  rw [affine_run 15 21351 4718592 v (by decide),
      affine_run 2 51303 11337408 v (by decide),
      show shortcutStep^[15] 21351=shortcutStep^[2] 51303 by decide +kernel,
      show shortcutSlope 15 21351*(4718592/2^15)=shortcutSlope 2 51303*(11337408/2^2)
        by decide +kernel]

theorem prices (h : live (U v)) : S (B v) ∧ S (C v) ∧ V (C v)<V (B v) := by
  have l : S (B v) := by
    rw [show B v=154+144*(88+19683*v) by unfold B; omega]
    apply Row314SparseTransport.support
    rw [show 4*(154+144*(88+19683*v))-1=U v by unfold U; omega]
    exact h
  have r : S (C v) := by
    rw [show C v=154+144*(36+8192*v) by unfold C; omega]
    apply Row314SparseTransport.support
    rw [show 4*(154+144*(36+8192*v))-1=H v by unfold H; omega]
    exact (relay v).preserve h
  have a : V (B v)=B v := TriplingOneFamilySparseRequests.rank_at_sparse l
  have b : V (C v)=C v := TriplingOneFamilySparseRequests.rank_at_sparse r
  exact ⟨l,r,by rw [a,b]; unfold B C; omega⟩

theorem agreement (inv : Inv P) (h : live (U v)) (low : Below V P (B v)) :
    Q P (B v) ↔ (P (X v) ↔ P (3*X v+14)) := by
  have a := label_iterate inv 4 (B v)
  have b := label_iterate inv 17 (C v)
  have c := label_iterate inv 13 (9*C v-1)
  rw [(arms v).1] at a
  rw [(arms v).2] at b
  rw [upper v] at c
  have gate := low (C v) (by unfold C; omega) (by unfold C; omega) (prices h).2.2
  have high : P (9*B v-1) ↔ P (3*X v+14) := (gate.trans c).symm.trans b
  unfold Q
  rw [a,high]

theorem transfer (h : live (U v)) (left : Meet (B v) (C v)) : Transfer (B v) (C v) :=
  ⟨by unfold C B; omega,⟨by unfold B; omega,by unfold B; omega⟩,
    fun _ => (prices h).2.1,left,⟨0,13,(upper v).symm⟩⟩

theorem base : live (U 0) ∧ Meet (B 0) (C 0) := by
  refine ⟨?_,40,91,?_⟩
  · unfold live
    decide +kernel
  decide +kernel

theorem old : Old (B 0) := by
  refine ⟨by decide,(prices base.1).1,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨x,y,i,j,xp,yp,l,r,fee⟩
    have f := (Nat.mul_le_mul_left 196609 (le_max_left x y)).trans_lt fee
    change 196609*x<12826 at f
    omega
  · rintro ⟨_,_,y,g,yp,fee,h⟩
    change 196609*y<12826 at fee
    omega
  · rintro ⟨x,h,_⟩
    unfold B SparseGate881.B SparseGate881.k SparseReverseBlocks.buyer at h
    omega
  · rintro ⟨l,q,w,x,h,_⟩
    unfold B SparseMixedGate.B SparseReverseBlocks.buyer at h
    omega
  · rintro ⟨k,p,q,w,x,h,_,_,⟨z,hz⟩⟩
    unfold B SparseReverseBlocks.buyer at h
    unfold SparseReverseBlocks.tower at hz
    omega
  rintro ⟨k,d,q,z,w,x,h,_,_,⟨m,hm⟩⟩
  unfold B SparseReverseBlocks.buyer at h
  unfold SparseReverseBlocks.tower at hm
  omega

theorem unpaid : ¬ForwardPaid (B 0) := by
  rintro ⟨i,j,p,h,_⟩
  change 196609*shortcutStep^[i] (B 0) ≤ 12826 at h
  omega

theorem strict : Old 12826 ∧ ¬ForwardPaid 12826 ∧ Transfer 12826 5338 ∧
    S 5338 ∧ V 5338 < V 12826 ∧ Paid 12826 := by
  have x := transfer base.1 base.2
  exact ⟨old,unpaid,x,(prices base.1).2.1,(prices base.1).2.2,x.paid⟩

#print axioms arms
#print axioms upper
#print axioms relay
#print axioms prices
#print axioms agreement
#print axioms transfer
#print axioms strict
end CollatzConjecture.Row314Gate89

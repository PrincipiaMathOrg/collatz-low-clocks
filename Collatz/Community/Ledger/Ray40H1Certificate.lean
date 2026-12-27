import Collatz.Community.Ledger.Ray40BridgeCore
import Collatz.Community.Ledger.Ray40OrbitCheck

/- Reconstruct a simultaneous H1 contact from an integer row,
as in n-ad8ab53a7b. Two shortcut calculations verify both affine
identities. No symbolic tariff reductions inside the row data. -/
namespace CollatzConjecture.Ray40H1Certificate
open Function
open RayFortyReturns (Trace clock)
open Ray40BridgeCore (Match Bridge h1 bias)
open Ray40OrbitCheck (Cert translate)
open Ray40IntervalCorePrice (old)
open Row314CostedPointed (K)
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

abbrev R : ℕ := 2^352 * 384

theorem start {w : List Bool} {x d d₀ k : ℕ} (tr : Trace w x d) (unit : x%9=1)
    (sm : d₀ < 9^(w.length+1))
    (cert : 2^clock w*d₀ = 9^w.length+bias w+9^(w.length+1)*k) :
    ∃ u, d=d₀+9^(w.length+1)*u ∧ x=1+9*k+9*2^clock w*u := by
  obtain ⟨u,rfl⟩ := Ray40BridgeCore.chart tr unit
    (((by decide : Nat.Coprime 9 2).pow_left (w.length+1)).pow_right (clock w))
    (dvd_refl _) sm cert
  refine ⟨u,rfl,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<9^w.length)
  have sum : 9^w.length*x+bias w = 9^w.length*(1+9*k+9*2^clock w*u)+bias w := by
    rw [←Ray40BridgeCore.identity tr,Nat.mul_add,cert,pow_succ]
    ring
  exact Nat.add_right_cancel sum

theorem pair {j c s d m : ℕ} (cp : 0<c) (dp : 0<d)
    (ok : (Cert j c s d m ∧ Cert j (9*c-1) (9*s) (9*d-1) (9*m)) ∨
          (Cert j c s (9*d-1) (9*m) ∧ Cert j (9*c-1) (9*s) d m))
    (u : ℕ) : Match j (c+2^j*(s*u)) (d+m*u) := by
  have top : 9*(c+2^j*(s*u))-1 = 9*c-1+2^j*((9*s)*u) := by
    rw [Nat.mul_add,show 9*(2^j*(s*u))=2^j*((9*s)*u) by ring]
    omega
  have finish : 9*(d+m*u)-1 = 9*d-1+9*m*u := by
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  unfold Match
  rw [top,finish]
  rcases ok with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl ⟨translate a u,translate b u⟩
  · exact Or.inr ⟨translate a u,translate b u⟩

theorem entry (w : List Bool) (j c s d k : ℕ)
    (row : c%576=82) (stride : 576∣2^j*s)
    (dp : 0<d) (sm : d<9^(w.length+1))
    (cert : 2^clock w*d=9^w.length+bias w+9^(w.length+1)*k)
    (base : c≤384*(1+9*k)) (rate : 2^j*s≤384*(9*2^clock w))
    (arms :
      (Cert j c s d (9^(w.length+1)) ∧
        Cert j (9*c-1) (9*s) (9*d-1) (9*9^(w.length+1))) ∨
      (Cert j c s (9*d-1) (9*9^(w.length+1)) ∧
        Cert j (9*c-1) (9*s) d (9^(w.length+1)))) : Bridge R w := by
  intro x y tr unit
  obtain ⟨u,rfl,rfl⟩ := start tr unit sm cert
  have one : (c+2^j*(s*u))%576=82 := by
    obtain ⟨t,h⟩ := stride
    rw [←Nat.mul_assoc,h,Nat.mul_assoc,Nat.add_mul_mod_self_left,row]
  refine ⟨c+2^j*(s*u),j,by omega,?_,pair (by omega : 0<c) dp arms u⟩
  apply (h1 one).trans
  apply Nat.mul_le_mul_left
  unfold R
  rw [Nat.mul_assoc (2^352:ℕ)]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add 384 (1+9*k),←Nat.mul_assoc (2^j),←Nat.mul_assoc 384 (9*2^clock w)]
  exact Nat.add_le_add base (Nat.mul_le_mul_right _ rate)

#print axioms start
#print axioms pair
#print axioms entry
end CollatzConjecture.Ray40H1Certificate

/- The F^16 alternative in n-6416f889b2 and a direct G^19 contact.
The source of either block may be any nonnegative 1 mod 9 integer.
No credit threshold or assumption on earlier letters is needed. -/
namespace CollatzConjecture.Ray40ShortBlocks
open RayFortyReturns (B E Trace ix clock)
open Ray40BridgeCore (Bridge split_word buy)
open Ray40H1Certificate (start pair)
open Ray40OrbitCheck (Cert glue)
open Ray40IntervalCorePrice (old)
open Row314CostedPointed (K)
open Row314JointInterior
open FifthBatchPhysical (stock)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

private theorem floor_cost {d : ℕ} (five : d%2304=2098)
    (nr : ¬Row314OwnThreeFourFive.Raised d) (donor : Row314LocalizedFootprints.LowDonors d) : old d≤K*d := by
  classical
  have st := DirectInteriorWalletPrice.floor_stock five nr (.inl donor)
  by_cases mark : DirectInteriorWalletPrice.Mark Extra d
  · rw [show old d=d from Row314CostlyTerminalLift.at_discount mark]
    exact Nat.le_mul_of_pos_left d (Nat.succ_pos _)
  · rw [show old d=K*stock d from Row314CostlyTerminalLift.at_retained mark,st]

theorem receiptF16 (u : ℕ) :
    old (363308489790274648655661106+2^87*(9*u)) ≤ K*(363308489790274648655661106+2^87*(9*u)) := by
  apply floor_cost
  · omega
  · unfold Row314OwnThreeFourFive.Raised; omega
  · apply Or.inr
    apply Or.inl
    refine ⟨b41472_22194,.b41472_22194Path,b41472_22194[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (363308489790274648655661106+2^87*(9*u))%301989888=463603762%301989888
    omega

theorem lowF16 : Cert 87 363308489790274648655661106 9 39155122251391076 150094635296999121 := by
  have t0 : Cert 14 363308489790274648655661106 9 48495829295125162146602225 19683 := ⟨by decide +kernel⟩
  have t1 : Cert 14 48495829295125162146602225 19683 6473411783962324805579780 43046721 := ⟨by decide +kernel⟩
  have t2 : Cert 14 6473411783962324805579780 43046721 864096165254248312365908 94143178827 := ⟨by decide +kernel⟩
  have t3 : Cert 14 864096165254248312365908 94143178827 474662200151869800494 847288609443 := ⟨by decide +kernel⟩
  have t4 : Cert 14 474662200151869800494 847288609443 7039972817193869722 205891132094649 := ⟨by decide +kernel⟩
  have t5 : Cert 14 7039972817193869722 205891132094649 104413659337042868 50031545098999707 := ⟨by decide +kernel⟩
  have t6 : Cert 3 104413659337042868 50031545098999707 39155122251391076 150094635296999121 := ⟨by decide +kernel⟩
  have proof := (glue t0 (glue t1 (glue t2 (glue t3 (glue t4 (glue t5 t6))))))
  exact proof

theorem highF16 : Cert 87 3269776408112471837900949953 81 4350569139043453 16677181699666569 := by
  have t0 : Cert 14 3269776408112471837900949953 81 436462463656126459319420017 177147 := ⟨by decide +kernel⟩
  have t1 : Cert 14 436462463656126459319420017 177147 719267975995813867286642 4782969 := ⟨by decide +kernel⟩
  have t2 : Cert 14 719267975995813867286642 4782969 10667853892027756942789 1162261467 := ⟨by decide +kernel⟩
  have t3 : Cert 14 10667853892027756942789 1162261467 52740244461318866722 94143178827 := ⟨by decide +kernel⟩
  have t4 : Cert 14 52740244461318866722 94143178827 2346657605731289908 68630377364883 := ⟨by decide +kernel⟩
  have t5 : Cert 14 2346657605731289908 68630377364883 34804553112347624 16677181699666569 := ⟨by decide +kernel⟩
  have t6 : Cert 3 34804553112347624 16677181699666569 4350569139043453 16677181699666569 := ⟨by decide +kernel⟩
  have proof := (glue t0 (glue t1 (glue t2 (glue t3 (glue t4 (glue t5 t6))))))
  exact proof

theorem hitF16 : Bridge 129 (List.replicate 16 false) := by
  intro x d tr unit
  obtain ⟨u,rfl,rfl⟩ := start (d₀:=4350569139043453) (k:=315371952942946741227698) tr unit
    (by decide +kernel) (by decide +kernel)
  refine ⟨363308489790274648655661106+2^87*(9*u),87,by omega,?_,?_⟩
  · apply (receiptF16 u).trans
    apply Nat.mul_le_mul_left
    rw [show clock (List.replicate 16 false)=80 by decide +kernel]
    omega
  · exact pair (j:=87) (c:=363308489790274648655661106) (s:=9) (d:=4350569139043453) (m:=16677181699666569)
      (by decide) (by decide) (Or.inr ⟨lowF16,highF16⟩) u

theorem receiptG19 (u : ℕ) :
    old (7168909867181608600765816830692146+2^108*(27*u)) ≤ K*(7168909867181608600765816830692146+2^108*(27*u)) := by
  apply floor_cost
  · omega
  · unfold Row314OwnThreeFourFive.Raised; omega
  · apply Or.inr
    apply Or.inl
    refine ⟨b41472_17586,.b41472_17586Path,b41472_17586[8]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (7168909867181608600765816830692146+2^108*(27*u))%38654705664=93701016370%38654705664
    omega

theorem lowG19 : Cert 108 7168909867181608600765816830692146 27 9947180830137487201 12157665459056928801 := by
  have t0 : Cert 14 7168909867181608600765816830692146 27 318977984202599650266008329441808 19683 := ⟨by decide +kernel⟩
  have t1 : Cert 14 318977984202599650266008329441808 19683 1576978559595371806124674968554 1594323 := ⟨by decide +kernel⟩
  have t2 : Cert 14 1576978559595371806124674968554 1594323 23389025267436239556170411216 387420489 := ⟨by decide +kernel⟩
  have t3 : Cert 14 23389025267436239556170411216 387420489 38543925916795560792028876 10460353203 := ⟨by decide +kernel⟩
  have t4 : Cert 14 38543925916795560792028876 10460353203 571665893419270097196230 2541865828329 := ⟨by decide +kernel⟩
  have t5 : Cert 14 571665893419270097196230 2541865828329 25436061786050286917485 1853020188851841 := ⟨by decide +kernel⟩
  have t6 : Cert 14 25436061786050286917485 1853020188851841 377256043335584699765 450283905890997363 := ⟨by decide +kernel⟩
  have t7 : Cert 10 377256043335584699765 450283905890997363 9947180830137487201 12157665459056928801 := ⟨by decide +kernel⟩
  have proof := (glue t0 (glue t1 (glue t2 (glue t3 (glue t4 (glue t5 (glue t6 t7)))))))
  exact proof

theorem highG19 : Cert 108 64520188804634477406892351476229313 243 89524627471237384808 109418989131512359209 := by
  have t0 : Cert 14 64520188804634477406892351476229313 243 2870801857823396852394074964976268 177147 := ⟨by decide +kernel⟩
  have t1 : Cert 14 2870801857823396852394074964976268 177147 127735263327225116296098672452864 129140163 := ⟨by decide +kernel⟩
  have t2 : Cert 14 127735263327225116296098672452864 129140163 210501227406926156005533700943 3486784401 := ⟨by decide +kernel⟩
  have t3 : Cert 14 210501227406926156005533700943 3486784401 9366173997781321272463016845 2541865828329 := ⟨by decide +kernel⟩
  have t4 : Cert 14 9366173997781321272463016845 2541865828329 15434979122320292624298185 68630377364883 := ⟨by decide +kernel⟩
  have t5 : Cert 14 15434979122320292624298185 68630377364883 686773668223357746772058 50031545098999707 := ⟨by decide +kernel⟩
  have t6 : Cert 14 686773668223357746772058 50031545098999707 30557739510182360680960 36472996377170786403 := ⟨by decide +kernel⟩
  have t7 : Cert 10 30557739510182360680960 36472996377170786403 89524627471237384808 109418989131512359209 := ⟨by decide +kernel⟩
  have proof := (glue t0 (glue t1 (glue t2 (glue t3 (glue t4 (glue t5 (glue t6 t7)))))))
  exact proof

theorem hitG19 : Bridge 1 (List.replicate 19 true) := by
  intro x d tr unit
  obtain ⟨u,rfl,rfl⟩ := start (d₀:=9947180830137487201) (k:=16992971537023072238827078895629405) tr unit
    (by decide +kernel) (by decide +kernel)
  refine ⟨7168909867181608600765816830692146+2^108*(27*u),108,by omega,?_,?_⟩
  · apply (receiptG19 u).trans
    apply Nat.mul_le_mul_left
    rw [show clock (List.replicate 19 true)=114 by decide +kernel]
    omega
  · exact pair (j:=108) (c:=7168909867181608600765816830692146) (s:=27) (d:=9947180830137487201) (m:=12157665459056928801)
      (by decide) (by decide) (Or.inl ⟨lowG19,highG19⟩) u

theorem paid {u w z : List Bool} {v d R : ℕ}
    (tr : Trace (u++(w++z)) (E v) d)
    (hit : Bridge R w) (low : R≤5387) :
    Row314PaidCrossed.PaidCrossed old (ix v) := by
  obtain ⟨x,pre,rest⟩ := split_word tr
  obtain ⟨y,block,_⟩ := split_word rest
  apply buy pre block hit
  have le : x≤E v := by
    have h : 0<RayFortyReturns.credit u := by
      suffices ∀ t, 0<RayFortyReturns.credit t from this u
      intro t
      induction t with
      | nil => decide
      | cons b u ih =>
        rw [RayFortyReturns.credit]
        exact Nat.mul_pos (by cases b <;> decide) ih
    exact (Nat.le_mul_of_pos_left x h).trans
      (RayFortyReturns.travel pre (RayFortyReturns.physical v).1).2.2.1
  exact ((Nat.mul_le_mul low le).trans_lt (RayFortyReturns.physical v).2.1).trans_le
    (Nat.le_mul_of_pos_left _ (by decide))

theorem paid_F16 {u z : List Bool} {v d : ℕ}
    (tr : Trace (u++(List.replicate 16 false++z)) (E v) d) :
    Row314PaidCrossed.PaidCrossed old (ix v) := paid tr hitF16 (by decide)

theorem paid_G19 {u z : List Bool} {v d : ℕ}
    (tr : Trace (u++(List.replicate 19 true++z)) (E v) d) :
    Row314PaidCrossed.PaidCrossed old (ix v) := paid tr hitG19 (by decide)

#print axioms hitF16
#print axioms hitG19
#print axioms paid_F16
#print axioms paid_G19
end CollatzConjecture.Ray40ShortBlocks

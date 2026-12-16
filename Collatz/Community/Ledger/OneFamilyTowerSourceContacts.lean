import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.OneFamilyTowerSourceContacts
open Function
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

private theorem run (i a s b d k : ℕ) (div : 2^i ∣ s)
    (base : shortcutStep^[i] a=b) (slope : shortcutSlope i a*(s/2^i)=d) :
    shortcutStep^[i] (a+s*k)=b+d*k := by
  obtain ⟨u,hu⟩ := div
  have quotient : s/2^i=u := by rw [hu,Nat.mul_comm,Nat.mul_div_cancel];exact Nat.two_pow_pos i
  rw [quotient] at slope
  rw [show a+s*k=a+2^i*(u*k) by rw [hu];ring,shortcutIterate_add_pow,base,← Nat.mul_assoc,slope]

private theorem voucher (i w d n e target slope j : ℕ)
    (dw : 2^i ∣ d) (wb : shortcutStep^[i] w=target)
    (ws : shortcutSlope i w*(d/2^i)=slope)
    (dn : 2^1 ∣ e) (nb : shortcutStep^[1] n=target)
    (ns : shortcutSlope 1 n*(e/2^1)=slope)
    (positive : 0<w) (below : w<n) (slope_le : d≤e) (base_unit : w%3=2) (slope_unit : d%3=0) :
    ∃ y : ℕ, 0<y ∧ y<n+e*j ∧ y%3≠0 ∧ shortcutStep^[i] y=shortcutStep (n+e*j) := by
  refine ⟨w+d*j,Nat.add_pos_left positive _,Nat.add_lt_add_of_lt_of_le below (Nat.mul_le_mul_right j slope_le),?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod,base_unit,slope_unit]
    simp
  · exact (run i w d target slope j dw wb ws).trans (run 1 n e target slope j dn nb ns).symm

theorem three_source_contacts (j : ℕ) :
    let k := 179245137192143690680852495330226202731541+403616643520773934601784552670230657982464*j
    (∃ w : ℕ, 0<w ∧ w<4*(10+144*k)-1 ∧ w%3≠0 ∧ shortcutStep^[42] w=shortcutStep (4*(10+144*k)-1)) ∧
    (∃ w : ℕ, 0<w ∧ w<2*(17+243*k)-1 ∧ w%3≠0 ∧ shortcutStep^[132] w=shortcutStep (2*(17+243*k)-1)) ∧
    (∃ w : ℕ, 0<w ∧ w<(17+243*k)/4-1 ∧ w%3≠0 ∧ shortcutStep^[26] w=shortcutStep ((17+243*k)/4-1)) := by
  let k := 179245137192143690680852495330226202731541+403616643520773934601784552670230657982464*j
  change (∃ w : ℕ, 0<w ∧ w<4*(10+144*k)-1 ∧ w%3≠0 ∧ shortcutStep^[42] w=shortcutStep (4*(10+144*k)-1)) ∧
    (∃ w : ℕ, 0<w ∧ w<2*(17+243*k)-1 ∧ w%3≠0 ∧ shortcutStep^[132] w=shortcutStep (2*(17+243*k)-1)) ∧
    (∃ w : ℕ, 0<w ∧ w<(17+243*k)/4-1 ∧ w%3≠0 ∧ shortcutStep^[26] w=shortcutStep ((17+243*k)/4-1))
  have s0 : 4*(10+144*k)-1=103245199022674765832171037310210292773367655+232483186667965786330627902338052858997899264*j := by dsimp [k]; omega
  have s12172 : 2*(17+243*k)-1=87113136675381833670894312730489934527528959+196157688751096132216467292597732099779477504*j := by dsimp [k]; omega
  have s13203 : (17+243*k)/4-1=10889142084422729208861789091311241815941119+24519711093887016527058411574716512472434688*j := by dsimp [k]; omega
  rw [s0,s12172,s13203]
  refine ⟨?_,?_,?_⟩
  · exact voucher 42 89319660835210010074676496893137715948077055 201126246834112170737953713060800838953336832
      103245199022674765832171037310210292773367655 232483186667965786330627902338052858997899264
      154867798534012148748256555965315439160051483 348724780001948679495941853507079288496848896 j
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact voucher 132 59422229436263407899511744039612763231748095 133804471191183738849214309635890169035882496
      87113136675381833670894312730489934527528959 196157688751096132216467292597732099779477504
      130669705013072750506341469095734901791293439 294236533126644198324700938896598149669216256 j
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact voucher 26 8487963057862194114463833365211367768257023 19112837387997044228759204010262201783812096
      10889142084422729208861789091311241815941119 24519711093887016527058411574716512472434688
      16333713126634093813292683636966862723911679 36779566640830524790587617362074768708652032 j
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms three_source_contacts
end CollatzConjecture.OneFamilyTowerSourceContacts

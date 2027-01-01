import Collatz.Community.Ledger.SparsePhysicalBinary
import Collatz.Community.Ledger.DeepMersenneOriginalFork

/-!
# Ternary phases and the historical horizon at the actual sparse half-parent

At every exact primary height, the physical half-parent visits every ternary
residue compatible with 5 modulo 9, at cofinally many genuine original sparse
parents. An ordinary donor to the binary upper or its first iterate reaches
the original upper in at most two more steps. At deep parents the historical
test already accepts such a donor whenever those steps fit its bit horizon.
-/

namespace CollatzConjecture.SparsePhysicalTernary

open Function
open TriplingMersenneSupport (S)
open SparsePhysicalBinary (parent wallet)
open TriplingFullHorizonResidual (Residual4)
open TriplingFixedHeightMersenneLifts (rowZero)

private theorem row_mem : rowZero∈TriplingMersenneSupport.paperRequests := by
  apply List.mem_append_left
  exact List.mem_cons_self

/-- Each ternary class of the physical parameter k occurs at every exact
primary depth on cofinally many actual row-zero Mersenne lifts. -/
theorem parameter_class (L H k₀ bound : ℕ) :
    ∃ k w e, bound<k ∧ 0<w ∧ Odd w ∧ 0<e ∧ 243*k+17=2^L*w ∧
      3^(L+2)*w+1=2^e ∧ k ≡ k₀ [MOD 3^H] ∧ S (parent k) := by
  let M:=3^(H+5)
  have cm : (2^L).Coprime M := ((by decide : Nat.Coprime 2 3).pow_left L).pow_right (H+5)
  obtain ⟨b,_,phase⟩:=Nat.exists_mul_mod_eq_of_coprime (243*k₀+17) cm (by dsimp [M];positivity)
  change 2^L*b ≡ 243*k₀+17 [MOD M] at phase
  have div : 243∣M := Nat.pow_dvd_pow 3 (by omega : 5≤H+5)
  have compatible : 2^L*b ≡ 17 [MOD 243] := (phase.of_dvd div).trans (by simp [Nat.ModEq])
  obtain ⟨s,e,w,k,sb,wb,kb,ex,mers,row,wr⟩ :=
    DeepMersenneTernaryRealization.prescribed_parent L (H+5) b bound (by omega) compatible
  have sp : 0<s := by omega
  have ep : 0<e := by rw [ex]; positivity
  have wp : 0<w := by omega
  have odd : Odd w := by
    apply Nat.odd_iff.mpr
    have dvd2 : 2∣2^e := dvd_pow_self 2 ep.ne'
    have ev:=Nat.mod_eq_zero_of_dvd dvd2
    by_contra no
    have wo : w%2=0 := by omega
    have tw : (3^(L+2)*w)%2=0 := by rw [Nat.mul_mod,wo];simp
    omega
  have pm : 243*k+17 ≡ 243*k₀+17 [MOD M] := by
    rw [row]
    exact (wr.mul_left (2^L)).trans phase
  have bare:=Nat.ModEq.add_right_cancel' 17 pm
  have fac : M=243*3^H := by dsimp [M];rw [pow_add];ring
  rw [fac] at bare
  have kc : k ≡ k₀ [MOD 3^H] := Nat.ModEq.mul_left_cancel' (by decide : 243≠0) bare
  have lift : 3^(L+2)*w+1=2^((e-1)+1) := by rw [show (e-1)+1=e by omega,mers]
  exact ⟨k,w,e,kb,wp,odd,ep,row,mers,kc,
    TriplingFixedHeightMersenneLifts.lift_sparse row_mem k L w (e-1) (by omega) wp row lift⟩

/-- Every compatible ternary residue of u=B/2 is represented cofinally by
genuine original sparse parents, with its actual primary height specified. -/
theorem genuine_half_class (L H a bound : ℕ) (profile : a%9=5) :
    ∃ k w e, bound<k ∧ 0<w ∧ Odd w ∧ 0<e ∧ 243*k+17=2^L*w ∧ 3^(L+2)*w+1=2^e ∧
      wallet k ≡ a [MOD 3^H] ∧ S (parent k) ∧ 2*wallet k=parent k := by
  let v:=(a-5)/9
  have f : a=5+9*v := by dsimp [v];omega
  have cp : (8:ℕ).Coprime (3^H) := (by decide : Nat.Coprime 8 3).pow_right H
  obtain ⟨k₀,_,e0⟩:=Nat.exists_mul_mod_eq_of_coprime v cp (by positivity)
  change 8*k₀ ≡ v [MOD 3^H] at e0
  obtain ⟨k,w,e,big,wp,odd,ep,row,mers,kphase,live⟩ := parameter_class L H k₀ bound
  have p := ((((kphase.mul_left 8).trans e0).mul_left 9).add_left 5)
  have address : wallet k ≡ a [MOD 3^H] := by
    rw [f]
    change 5+72*k ≡ 5+9*v [MOD 3^H]
    simpa only [←Nat.mul_assoc] using p
  exact ⟨k,w,e,big,wp,odd,ep,row,mers,address,live,by unfold wallet parent;omega⟩

private theorem raw_upper (k : ℕ) :
    shortcutStep (8*wallet k-1)=12*wallet k-1 ∧
      shortcutStep (12*wallet k-1)=9*parent k-1 := by
  have pos : 0<wallet k := by unfold wallet;omega
  have phys : parent k=2*wallet k := by unfold wallet parent;omega
  constructor
  · rw [TowerJumpIsCollatz.ss_odd _ (by omega)];omega
  · rw [TowerJumpIsCollatz.ss_odd _ (by omega),phys];omega

/-- The historical mixed forward/ancestor test already accepts when the
deep lower's 81 forward steps and the upper donor fit the original clocks. -/
theorem historic_accepts {L w k j y : ℕ} (deep : 77≤L) (wp : 0<w)
    (row : 243*k+17=2^L*w) (long : 81≤(parent k).log2+1)
    (yp : 0<y) (paid : 196609*y≤parent k)
    (clock : j≤(parent k).log2+1) (arr : shortcutStep^[j] y=9*parent k-1) :
    ¬Residual4 (parent k) := by
  have low:=TriplingFixedHeightMersenneLifts.lower_cheap k L w deep wp row
  have fw : ResistantTwoBlockNative.forwardCheck (parent k) (parent k)=true :=
    (ResistantTwoBlockNative.forwardCheck_true _ _).mpr ⟨81,long,low⟩
  have up : TriplingShortAncestorResidual.shortAncestor (parent k) (9*parent k-1)=true :=
    (TriplingShortAncestorResidual.shortAncestor_iff ..).mpr ⟨y,j,yp,paid,clock,arr⟩
  have accepted : TriplingFullHorizonResidual.test4 k=true := by
    unfold TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test TriplingShortAncestorResidual.extended
    change (((_ || (ResistantTwoBlockNative.forwardCheck (parent k) (parent k) &&
      TriplingShortAncestorResidual.shortAncestor (parent k) (9*parent k-1))) || _) || _) = true
    simp [fw,up]
  unfold Residual4
  rw [show (parent k)/144=k by unfold parent;omega,accepted]
  decide

/-- At a genuine deep residual gate the earlier binary upper and its first
iterate cannot receive a donor within the historical horizon, including
the one or two extra steps to the original upper. -/
theorem initial_upper_horizon {L w k j y : ℕ} (deep : 77≤L) (wp : 0<w)
    (row : 243*k+17=2^L*w) (long : 81≤(parent k).log2+1)
    (residual : Residual4 (parent k)) (yp : 0<y) (paid : 196609*y≤parent k) :
    (shortcutStep^[j] y=8*wallet k-1 → (parent k).log2+1<j+2) ∧
    (shortcutStep^[j] y=12*wallet k-1 → (parent k).log2+1<j+1) := by
  obtain ⟨one,two⟩ := raw_upper k
  constructor
  · intro hit
    by_contra! early
    apply historic_accepts deep wp row long yp paid early _ residual
    rw [show j+2=2+j by omega,iterate_add_apply,hit]
    change shortcutStep (shortcutStep (8*wallet k-1))=_
    rw [one,two]
  · intro hit
    by_contra! early
    apply historic_accepts deep wp row long yp paid early _ residual
    rw [iterate_succ_apply',hit,two]

/-- A positive affordable ternary donor for the first ordinary iterate of
the named upper binary endpoint. There are a odd steps and e halvings. -/
structure UpperReceipt (k a e v : ℕ) : Prop where
  cofactor : 0<v
  address : 3^a*v=2^e*(12*wallet k-1)+1
  donor : 0<2^a*v-1
  affordable : 196609*(2^a*v-1)≤parent k

theorem upper_route {k a e v : ℕ} (r : UpperReceipt k a e v) :
    shortcutStep^[a+e] (2^a*v-1)=12*wallet k-1 := by
  rw [Nat.add_comm a e,iterate_add_apply,TriplingProfile214ThickOriginalS.odd_run_endpoint a v r.cofactor,
    r.address,Nat.add_sub_cancel,shortcutFork_halvings]

/-- On a historical deep residual, both parts of a successful initial
ternary receipt must grow with the physical bit horizon. In particular
a fixed number of preliminary doublings cannot isolate a new deep R4
family at unbounded height. -/
theorem residual_clock_cone {L w k a e v : ℕ} (deep : 77≤L) (wp : 0<w)
    (row : 243*k+17=2^L*w) (long : 81≤(parent k).log2+1)
    (residual : Residual4 (parent k)) (r : UpperReceipt k a e v) :
    2^(a+e)<3^a ∧ 3^a<6*2^(a+2*e) ∧ e<a ∧ a<4*e+6 ∧
      (parent k).log2+1<2*a ∧ (parent k).log2+1<5*e+6 := by
  let B:=parent k
  let u:=wallet k
  have phys : B=2*u := by unfold B u parent wallet;omega
  have up : 0<u := by unfold u wallet;omega
  have bp : 0<B := by omega
  have time := (initial_upper_horizon deep wp row long residual r.donor r.affordable).2 (upper_route r)
  change B.log2+1<a+e+1 at time
  have bh : B<2^(a+e) := (Nat.log2_lt bp.ne').mp (by omega)
  have mass : 3^a*v=2^e*(12*u-1)+1 := r.address
  have donor : 0<2^a*v-1 := r.donor
  have paid : 196609*(2^a*v-1)≤B := r.affordable
  have vbound : 2^a*v≤B := by omega
  have lower : 2^(a+e)<3^a := by
    have total : 2^(a+e)*v<3^a*v := by
      calc 2^(a+e)*v=2^e*(2^a*v) := by rw [pow_add];ring
        _ ≤ 2^e*B := Nat.mul_le_mul_left _ vbound
        _ ≤ 2^e*(12*u-1) := Nat.mul_le_mul_left _ (by omega)
        _ < 3^a*v := by omega
    exact lt_of_not_ge (fun le => total.not_ge (Nat.mul_le_mul_right v le))
  have upper : 3^a<6*2^(a+2*e) := by
    have ep : 0<2^e := by positivity
    have unshift : 12*u-1+1=6*B := by omega
    calc 3^a ≤ 3^a*v := Nat.le_mul_of_pos_right _ r.cofactor
      _ = 2^e*(12*u-1)+1 := mass
      _ ≤ 2^e*(12*u-1)+2^e := by omega
      _ = 2^e*((12*u-1)+1) := by ring
      _ = 2^e*(6*B) := by rw [unshift]
      _ = (6*2^e)*B := by ring
      _ < (6*2^e)*2^(a+e) := Nat.mul_lt_mul_of_pos_left bh (by positivity)
      _ = 6*2^(a+2*e) := by rw [show a+2*e=e+(a+e) by omega,pow_add];ring
  have few : e<a := by
    by_contra! le
    have too : 3^a≤2^(a+e) := by
      calc 3^a ≤ 4^a := Nat.pow_le_pow_left (by decide) a
        _ = 2^(2*a) := by rw [pow_mul];norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact lower.not_ge too
  have other : a<4*e+6 := by
    have powers : 2^(3*a)<2^(2*a+4*e+6) := by
      calc 2^(3*a)=8^a := by rw [pow_mul];norm_num
        _ ≤ 9^a := Nat.pow_le_pow_left (by decide) a
        _ = (3^a)^2 := by rw [←pow_mul,mul_comm a 2,pow_mul];norm_num
        _ < (6*2^(a+2*e))^2 := Nat.pow_lt_pow_left upper (by decide)
        _ ≤ 64*(2^(a+2*e))^2 := by rw [mul_pow];exact Nat.mul_le_mul_right _ (by decide)
        _ = (2:ℕ)^6*2^((a+2*e)*2) := by rw [pow_mul];norm_num
        _ = 2^(6+(a+2*e)*2) := (pow_add ..).symm
        _ = 2^(2*a+4*e+6) := by congr 1;omega
    have ex := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp powers
    omega
  exact ⟨lower,upper,few,other,by change B.log2+1<2*a;omega,by change B.log2+1<5*e+6;omega⟩

/-- The time condition on the first lower purchase follows from the
physical primary depth alone once L reaches 81. -/
theorem long_of_depth {L w k : ℕ} (deep : 81≤L) (wp : 0<w)
    (row : 243*k+17=2^L*w) : 81≤(parent k).log2+1 := by
  have pow : 2^81≤2^L*w := (Nat.pow_le_pow_right (by decide : 0<2) deep).trans
    (Nat.le_mul_of_pos_right _ wp)
  rw [←row] at pow
  have cash : 2^80≤parent k := by unfold parent;norm_num at pow ⊢;omega
  have pos : parent k≠0 := by unfold parent;omega
  have low := (Nat.le_log2 pos).mpr cash
  omega

#print axioms residual_clock_cone
#print axioms long_of_depth
#print axioms parameter_class
#print axioms genuine_half_class
#print axioms historic_accepts
#print axioms initial_upper_horizon

end CollatzConjecture.SparsePhysicalTernary

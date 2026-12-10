import Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockFixedBarrier

/-! # The positive-center obstruction without donor admission

Every positive integer below nineteen has a trajectory avoiding both
nineteen and 170. Pulling a bounded-odd word back to its center therefore
works for every positive cheaper source. At every fixed physical grade,
both original arms of cofinally many genuine terminals miss all cheaper
sources of an odd block followed by a halving block.
-/
namespace CollatzConjecture.OriginalPositiveCenterUnrestrictedBarrier

open Function
open OriginalPositiveCenterTwoBlock (word word_counts)
open OriginalPositiveCenterTwoBlockBarrier (block_iff clock_bound)
open OriginalPositiveCenterTwoBlockSparseBarrier (Possible clear_precision)
open OriginalSinglePairReduction (upper)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open TriplingMersenneSupport (S)
open TriplingPhysicalBitHorizonWords (Route odds itinerary)
open private upper_phase grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private grade_of_class entrance from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private ten dyadic from Collatz.Community.Ledger.OriginalSignedWallExitIterationRealization
open private outer_ok from Collatz.Community.Ledger.OriginalSignedWallTerminalClass
open private first_chain final_binary from Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockSparseBarrier
open private bounded_start from Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockFixedBarrier
open private prefix_replay from Collatz.Community.Ledger.OriginalSignedWallInverseClocks
local notation "T" => shortcutStep

private def basin : List ℕ := List.range 19 ++ [20,23,26,35,40,53,80]

/-- Thirteen is the first common time by which all positive starts below
nineteen have entered the cycle through one and two. -/
theorem cycle_time :
    (∀ v : Fin 19, 0<v.val → T^[13] v.val=1 ∨ T^[13] v.val=2) ∧ T^[12] 18=4 := by decide +kernel

/-- All positive starts below the center avoid both endpoints at every
ordinary clock. The finite set used at nineteen is closed under T. -/
theorem centers {b v : ℕ} (sector : b=1 ∨ b=19) (positive : 0<v) (small : v<b) (j : ℕ) :
    T^[j] v≠b ∧ T^[j] v≠upper b := by
  rcases sector with rfl|rfl
  · omega
  · have closed : ∀ x∈basin, T x∈basin := by
      intro x hx
      exact of_decide_eq_true (List.all_eq_true.mp
        (by decide +kernel : basin.all (fun x=>decide (T x∈basin))=true) x hx)
    have member : T^[j] v∈basin := by
      induction j with
      | zero => exact List.mem_append_left _ (List.mem_range.mpr small)
      | succ j ih => rw [iterate_succ_apply'];exact closed _ ih
    have avoid : 19∉basin ∧ upper 19∉basin := by decide +kernel
    exact ⟨fun h=>avoid.1 (h ▸ member),fun h=>avoid.2 (h ▸ member)⟩

/-- Every positive cheaper ordinary source on either arm spends more than
H odd steps, without a residue or tariff hypothesis on that source. -/
theorem odd_cost {H b Y C X : ℕ} {w : List Bool} (sector : b=1 ∨ b=19) (scope : b≤Y)
    (near : Y ≡ b [MOD 3^(H+2)]) (cp : 0<C) (cheap : C<Y)
    (arm : X=Y ∨ X=upper Y) (path : Route w C X) : H<odds w := by
  by_contra! budget
  have bp : 0<b := by omega
  have block {a t : ℕ} (pos : 0<a) (size : a≤t) (addr : t ≡ a [MOD 3^(H+2)])
      (ratio : a*Y≤t*b) (route : Route w C t) (side : a=b ∨ a=upper b) : False := by
    obtain ⟨v,vp,atCenter,_,bound⟩:=OriginalGradeTwoInverseBarrier.pull pos size addr cp route budget
    have small : v<b := by
      by_contra! high
      have costUpper:=(Nat.mul_le_mul_left t high).trans bound
      have less:=Nat.mul_lt_mul_of_pos_left cheap pos
      omega
    have no:=centers sector vp small w.length
    rcases side with rfl|rfl
    · exact no.1 (itinerary atCenter).1
    · exact no.2 (itinerary atCenter).1
  rcases arm with rfl|rfl
  · exact block bp scope near (Nat.mul_comm ..).le path (.inl rfl)
  · have lo : upper b+1=9*b := by unfold upper;omega
    have hi : upper Y+1=9*Y := by unfold upper;omega
    have ratio : upper b*Y≤upper Y*b := by nlinarith only [congrArg (·*Y) lo,congrArg (·*b) hi,scope]
    exact block (by omega) (by omega) (upper_phase bp scope near) ratio path (.inr rfl)

private theorem powers {H b Y C X a n m : ℕ} (sector : b=1 ∨ b=19) (scope : b≤Y)
    (near : Y ≡ b [MOD 3^(H+2)]) (cp : 0<C) (cheap : C<Y)
    (side : (X=Y ∧ a=b) ∨ (X=upper Y ∧ a=upper b)) (path : Route (word n m) C X) :
    3*m<2*n ∧ 2^n≤Y ∧ 3^(H+1)∣a*2^m+1 := by
  have bp : 0<b := by omega
  have xy : Y≤X := by rcases side with ⟨rfl,_⟩|⟨rfl,_⟩;omega;unfold upper;omega
  have price:=odd_cost sector scope near cp cheap (side.imp And.left And.left) path
  rw [(word_counts n m).2] at price
  obtain ⟨v,vp,ec,ex⟩:=block_iff.mp path
  have low : 2^n≤C+1 := ec ▸ Nat.le_mul_of_pos_right _ vp
  refine ⟨clock_bound (cheap.trans_le xy) path,by omega,?_⟩
  have short:=near.of_dvd (pow_dvd_pow 3 (by omega : H+1≤H+2))
  have target : X ≡ a [MOD 3^(H+1)] := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact short
    · exact upper_phase bp scope short
  have dv : 3^(H+1)∣2^m*X+1 := ex ▸ (pow_dvd_pow 3 (by omega : H+1≤n)).trans (dvd_mul_right _ _)
  rw [Nat.mul_comm a]
  exact Nat.modEq_zero_iff_dvd.mp (((target.mul_left (2^m)).add_right 1).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr dv))

/-- The same cubic price bound applies to all positive numerical donors. -/
theorem cubic {H b Y C X a n m : ℕ} (sector : b=1 ∨ b=19) (scope : b≤Y)
    (near : Y ≡ b [MOD 3^(H+2)]) (cp : 0<C) (cheap : C<Y)
    (side : (X=Y ∧ a=b) ∨ (X=upper Y ∧ a=upper b)) (path : Route (word n m) C X) :
    (3^(H+1)-1)^3<a^3*Y^2 := by
  obtain ⟨clock,floor,dv⟩:=powers sector scope near cp cheap side path
  have pos : 0<a := by rcases side with ⟨_,rfl⟩|⟨_,rfl⟩;omega;unfold upper;omega
  have size:=Nat.le_of_dvd (by positivity : 0<a*2^m+1) dv
  have bound : (2^m)^3<Y^2 := calc
    _=2^(3*m) := by rw [←pow_mul,Nat.mul_comm m]
    _<2^(2*n) := Nat.pow_lt_pow_right (by decide) clock
    _=(2^n)^2 := by rw [←pow_mul,Nat.mul_comm 2]
    _≤Y^2 := Nat.pow_le_pow_left floor _
  calc
    _≤(a*2^m)^3 := Nat.pow_le_pow_left (by omega) _
    _=a^3*(2^m)^3 := mul_pow ..
    _<_ := Nat.mul_lt_mul_of_pos_left bound (by positivity)

/-- At every sufficiently large prescribed precision, a genuine realization
in this size range is available with fixed initial grade and both runs. -/
theorem bounded_realization (d k r H b : ℕ) (deep : 244≤d) (sector : b=1 ∨ b=19)
    (room : 244+2*(d+24*(k+1)+19*(r+1))≤H) :
    ∃ w B C Z Y, Odd w ∧ H<w ∧ 3^(H+2)≤Y ∧ Y<B ∧ B≤2^(12*H) ∧ S B ∧ S C ∧
      ExactChain d k w B C Z ∧ Apart B H ∧ TerminalRun r Z Y ∧
      Y ≡ 328092159 [MOD 2^30] ∧ Y ≡ b [MOD 3^(H+2)] := by
  let s:=H+2
  let p:=19*(r+1)+s
  let S₀:=24*(k+1)+p
  have prec : 3 ≤ s := by dsimp only [s];omega
  have wide : 11≤p := by dsimp only [p];omega
  obtain ⟨a,_,selG⟩:=OriginalSignedWallExitTerminalClass.address_class (r+1) s b
  obtain ⟨y,tmp,ph⟩:=OriginalSignedWallExitTerminalClass.exact_iff.mp ((selG a).mpr (Nat.ModEq.refl a))
  have g10:=ten (entrance tmp (grade_of_class prec (grade_centers sector) ph))
  obtain ⟨t,small,selF⟩:=OriginalSignedWallTerminalClass.address_class d k p a
  have allow:=outer_ok wide g10 ((selF t).mpr (Nat.ModEq.refl t))
  obtain ⟨w,B,C,odd,phase,far,mass,wall,first,late,size⟩:=bounded_start (s:=S₀) (H:=H) deep small
    (by dsimp only [S₀,p,s];omega) (by dsimp only [S₀,p,s];omega) (by omega) allow
  obtain ⟨Z,chain,source⟩:=first_chain wide g10 mass wall first ((selF w).mpr phase)
  obtain ⟨Y,terminal,near⟩:=(OriginalSignedWallExitTerminalClass.terminal_iff prec
    (grade_centers sector) (dyadic chain.run chain.dyadic)).mp ((selG Z).mpr source)
  have minY : 3^s≤Y := by
    have lowB:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) prec
    change 27≤3^s at lowB
    by_contra! low
    have eq:=near.eq_of_lt_of_lt low (by omega)
    have prof:=terminal.profile
    omega
  have ysmall:=(terminal.run.le.trans chain.run.le).trans_lt first.same_pair.smaller
  exact ⟨w,B,C,Z,Y,odd,far,minY,ysmall,size,first.parent_sparse,first.child_sparse,chain,late,
    terminal,final_binary terminal,near⟩

/-- The cheaper source has no congruence restriction. This excludes all
positive two-block donors within the original numerical interval price. -/
theorem genuine (d k r N L h₀ b : ℕ) (deep : 244≤d) (sector : b=1 ∨ b=19) :
    ∃ H≥h₀, ∃ w B C Z Y, Odd w ∧ L<w ∧ L<B ∧ L<Y ∧ 3^(H+2)≤Y ∧ B≤2^(12*H) ∧ S B ∧ S C ∧
      ExactChain d k w B C Z ∧ Apart B (N+52) ∧ TerminalRun r Z Y ∧ Apart Y N ∧
      Y ≡ 328092159 [MOD 2^30] ∧ Y ≡ b [MOD 3^(H+2)] ∧
      ∀ {c X n m : ℕ}, 0<c → c<Y → (X=Y ∨ X=upper Y) → ¬Route (word n m) c X := by
  let h:=244+2*(d+N+L+h₀+24*(k+1)+19*(r+1))
  obtain ⟨H,oneOf,noL,noU⟩:=clear_precision h b (by dsimp only [h];omega) sector
  have room : 244+2*(d+N+L+h₀+24*(k+1)+19*(r+1))≤H := by change h≤H;omega
  obtain ⟨w,B,C,Z,Y,odd,far,minY,ysmall,size,sB,sC,chain,late,term,binary,near⟩:=
    bounded_realization d k r H b deep sector (by omega)
  have HL : H<3^(H+2) := (H.lt_pow_self (by decide : 1<(3:ℕ))).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have delayed : Apart B (N+52) := fun i hi j hj=>late i (by omega) j (by omega)
  refine ⟨H,by omega,w,B,C,Z,Y,odd,by omega,by omega,by omega,minY,size,sB,sC,chain,delayed,
    term,(prefix_replay chain term).apart delayed,binary,near,?_⟩
  intro c X n m cp cheap arm path
  have block {a : ℕ} (side : (X=Y ∧ a=b) ∨ (X=upper Y ∧ a=upper b)) : Possible a H := by
    obtain ⟨clock,floor,dv⟩:=powers sector (by omega) near cp cheap side path
    have nbound:=(Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (floor.trans (ysmall.le.trans size))
    exact ⟨m,by omega,dv⟩
  rcases arm with one|two
  · exact noL (block (.inl ⟨one,rfl⟩))
  · exact noU (block (.inr ⟨two,rfl⟩))

#print axioms centers
#print axioms cycle_time
#print axioms odd_cost
#print axioms cubic
#print axioms bounded_realization
#print axioms genuine
end CollatzConjecture.OriginalPositiveCenterUnrestrictedBarrier

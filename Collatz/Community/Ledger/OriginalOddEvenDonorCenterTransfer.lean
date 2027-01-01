import Collatz.Community.Ledger.OriginalOddEvenDonorMinimum
import Collatz.Community.Ledger.OriginalPositiveCenterUnrestrictedBarrier

/-! # Preserving the failure of a scalar donor test on genuine terminals

At any positive grade-two center, failure of the finite one-block test
persists on genuine terminal parents at arbitrarily high precision. The
small-odd cases transfer to the center. An independent choice between
two precisions removes all remaining halving exponents.
-/
namespace CollatzConjecture.OriginalOddEvenDonorCenterTransfer

open OriginalPositiveCenterTwoBlock (word word_counts)
open OriginalPositiveCenterTwoBlockBarrier (block_iff clock_bound)
open OriginalOddEvenDonorMinimum (accepts accepts_iff)
open OriginalPositiveCenterTwoBlockSparseBarrier (Possible)
open TriplingPhysicalBitHorizonWords (Route)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun grade)
open OriginalSignedWallFixedGradeDelay (Apart)
open TriplingMersenneSupport (S)
open private exponent_eq first_chain final_binary from Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockSparseBarrier
open private bounded_start from Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockFixedBarrier
open private grade_of_class entrance from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private ten dyadic from Collatz.Community.Ledger.OriginalSignedWallExitIterationRealization
open private outer_ok from Collatz.Community.Ledger.OriginalSignedWallTerminalClass

/-- All halving exponents compatible with depth h and the 12H-bit size
bound cannot also supply an exponent at depth 32h. -/
theorem clear (a h : ℕ) (small : a≤2^h) (deep : 16≤h) (unit : ¬3∣a) :
    ∃ H, (H=h ∨ H=32*h) ∧ ¬Possible a H := by
  by_cases present : Possible a h
  · refine ⟨32*h,Or.inr rfl,?_⟩
    rintro ⟨j,jc,dj⟩
    obtain ⟨i,ic,di⟩ := present
    have cap : 384*h<2*3^h := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le deep
      have linear : 16+t≤16*2^t := by
        have step : t+1≤2^t := Nat.lt_two_pow_self
        omega
      calc
        _ ≤ 384*(16*2^t) := Nat.mul_le_mul_left _ linear
        _ < 2*3^16*2^t := by
          rw [←Nat.mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
        _ ≤ 2*3^16*3^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) t)
        _ = _ := by rw [pow_add];ring
    have reduce : 3^(h+1)∣a*2^j+1 := (pow_dvd_pow 3 (by omega : h+1≤32*h+1)).trans dj
    have eqn := Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr di).trans
      (Nat.modEq_zero_iff_dvd.mpr reduce).symm)
    have same := Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr unit).pow_left (h+1)) eqn
    have ij := exponent_eq same (by omega) (by omega)
    have pos : 0<a*2^j+1 := by positivity
    have lower := Nat.le_of_dvd pos dj
    have upper : a*2^j≤2^(13*h) := calc
      _ ≤ 2^h*2^(12*h) := Nat.mul_le_mul small (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by rw [←pow_add];congr 1;omega
    have grow : 2^(13*h)+1<3^(32*h+1) := calc
      _ ≤ 2^(13*h+1) := by
        rw [pow_succ]
        have positive : 0<(2:ℕ)^(13*h) := by positivity
        omega
      _ < 2^(32*h+1) := Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
    omega
  · exact ⟨h,Or.inl rfl,present⟩

/-- At a cleared precision, every strictly smaller one-block source uses
at most H odd steps. There is no restriction on its even clock. -/
theorem no_long {b H Y c n m : ℕ} (near : Y ≡ b [MOD 3^(H+2)])
    (size : Y≤2^(12*H)) (clear : ¬Possible b H) (small : c<Y) (deep : ¬n≤H) :
    ¬Route (word n m) c Y := by
  intro path
  obtain ⟨v,vp,source,mass⟩ := block_iff.mp path
  have csize : 2^n≤c+1 := source ▸ Nat.le_mul_of_pos_right _ vp
  have cap := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (csize.trans ((by omega : c+1≤Y).trans size))
  have clock := clock_bound small path
  have div : 3^(H+1)∣2^m*Y+1 := mass ▸ (pow_dvd_pow 3 (by omega : H+1≤n)).trans (dvd_mul_right _ _)
  have same := ((near.of_dvd (pow_dvd_pow 3 (by omega : H+1≤H+2))).mul_left (2^m)).add_right 1
  have atCenter := Nat.modEq_zero_iff_dvd.mp (same.symm.trans (Nat.modEq_zero_iff_dvd.mpr div))
  exact clear ⟨m,by omega,by simpa only [Nat.mul_comm] using atCenter⟩

theorem no_donor {K b H Y c n m : ℕ} (fee : 1<K) (bp : 0<b) (scope : b≤Y)
    (absent : accepts false (b/K) b=false) (near : Y ≡ b [MOD 3^(H+2)])
    (size : Y≤2^(12*H)) (clear : ¬Possible b H) (cp : 0<c) (cash : K*c≤Y) :
    ¬Route (word n m) c Y := by
  intro path
  by_cases short : n≤H
  · have count : TriplingPhysicalBitHorizonWords.odds (word n m)≤H := by rw [(word_counts n m).2];exact short
    obtain ⟨v,vp,center,_,ratio⟩ := OriginalGradeTwoInverseBarrier.pull bp scope near cp path count
    have transfer : (K*v)*Y≤b*Y := calc
      _ = K*(Y*v) := by ring
      _ ≤ K*(b*c) := Nat.mul_le_mul_left _ ratio
      _ = b*(K*c) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ cash
    have price := Nat.le_of_mul_le_mul_right transfer (bp.trans_le scope)
    have ok := (accepts_iff false (b/K) bp).mpr ⟨v,vp,(Nat.le_div_iff_mul_le (by omega)).mpr
      (by simpa only [Nat.mul_comm] using price),by simp,n,m,center⟩
    rw [absent] at ok
    contradiction
  · have small : c<Y := by
      have two := (Nat.mul_le_mul_right c (show 2≤K from fee)).trans cash
      omega
    exact no_long near size clear small short path

/-- Realize any grade-two center with the original binary grade and both
run lengths held fixed. The extra digit forces a growing terminal. -/
theorem bounded (d k r H b : ℕ) (deep : 244≤d) (value : grade b=2) (small : b<3^(H+2))
    (room : 246+2*(d+24*(k+1)+19*(r+1))≤H) :
    ∃ w B C Z Y, H<w ∧ 3^(H+2)≤Y ∧ Y<B ∧ B≤2^(12*H) ∧ S B ∧ S C ∧
      ExactChain d k w B C Z ∧ Apart B H ∧ TerminalRun r Z Y ∧ Y ≡ b [MOD 3^(H+2)] := by
  let s:=H+3
  let p:=19*(r+1)+s
  let S₀:=24*(k+1)+p
  let b':=b+3^(H+2)
  have precision : 3 ≤ s := by dsimp only [s];omega
  have wide : 11≤p := by dsimp only [p,s];omega
  have bonus : b' ≡ b [MOD 3^(H+2)] := by dsimp only [b'];simp [Nat.ModEq]
  have g := grade_of_class (by omega : 3≤H+2) value bonus
  obtain ⟨a,_,selG⟩ := OriginalSignedWallExitTerminalClass.address_class (r+1) s b'
  obtain ⟨y,tmp,ph⟩ := OriginalSignedWallExitTerminalClass.exact_iff.mp ((selG a).mpr (Nat.ModEq.refl a))
  have g10 := ten (entrance tmp (grade_of_class precision g ph))
  obtain ⟨t,fit,selF⟩ := OriginalSignedWallTerminalClass.address_class d k p a
  have allow := outer_ok wide g10 ((selF t).mpr (Nat.ModEq.refl t))
  obtain ⟨w,B,C,odd,phase,far,mass,wall,first,late,size⟩ := bounded_start (s:=S₀) (H:=H)
    deep fit (by dsimp only [S₀,p,s];omega) (by dsimp only [S₀,p,s];omega) (by omega) allow
  obtain ⟨Z,chain,source⟩ := first_chain wide g10 mass wall first ((selF w).mpr phase)
  obtain ⟨Y,terminal,near⟩ := (OriginalSignedWallExitTerminalClass.terminal_iff precision g
    (dyadic chain.run chain.dyadic)).mp ((selG Z).mpr source)
  have rep : b'<3^s := by
    dsimp only [b',s]
    rw [show H+3=(H+2)+1 by omega,pow_succ (3:ℕ) (H+2)]
    omega
  have rem : Y%3^s=b' := (show Y%3^s=b'%3^s from near).trans (Nat.mod_eq_of_lt rep)
  have floor := Nat.mod_le Y (3^s)
  rw [rem] at floor
  exact ⟨w,B,C,Z,Y,far,Nat.le_trans (by dsimp only [b'];omega : 3^(H+2)≤b') floor,
    (terminal.run.le.trans chain.run.le).trans_lt first.same_pair.smaller,size,first.parent_sparse,
    first.child_sparse,chain,late,terminal,(near.of_dvd (pow_dvd_pow 3 (by dsimp only [s];omega))).trans bonus⟩

/-- Across cofinally many physical parents every strictly smaller scalar
source can be transferred to the same positive center. -/
theorem cofinal_short (d k r b N L H₀ : ℕ) (deep : 244≤d) (bp : 0<b)
    (unit : ¬3∣b) (value : grade b=2) :
    ∃ H≥H₀, ∃ w B C Z Y, L<w ∧ L<Y ∧ Y<B ∧ S B ∧ S C ∧
      ExactChain d k w B C Z ∧ Apart B N ∧ TerminalRun r Z Y ∧ Y ≡ b [MOD 3^(H+2)] ∧ b≤Y ∧
      ∀ {c n m}, c<Y → Route (word n m) c Y → n≤H := by
  let h:=246+2*(d+24*(k+1)+19*(r+1))+H₀+L+N+b.log2+1
  have small : b≤2^h := ((Nat.log2_lt bp.ne').mp (by dsimp only [h];omega)).le
  obtain ⟨H,depth,reject⟩ := clear b h small (by dsimp only [h];omega) unit
  have base : h≤H := by rcases depth with rfl|rfl <;> omega
  have floor : h<3^(H+2) := Nat.lt_of_lt_of_le (h.lt_pow_self (by decide : 1<(3:ℕ)))
    (Nat.pow_le_pow_right (by decide) (by omega))
  have fits : b<3^(H+2) := (small.trans (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) h)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨w,B,C,Z,Y,far,size,less,cap,sB,sC,chain,late,last,near⟩ := bounded d k r H b deep value
    fits (by dsimp only [h] at base;omega)
  exact ⟨H,by dsimp only [h] at base;omega,w,B,C,Z,Y,by dsimp only [h] at base;omega,
    ((by dsimp only [h];omega : L≤h).trans_lt floor).trans_le size,less,sB,sC,chain,
    fun i iBound j jBound => late i (by dsimp only [h] at base;omega) j (by dsimp only [h] at base;omega),
    last,near,fits.le.trans size,fun short route => Classical.byContradiction (fun no => no_long near (less.le.trans cap) reject short no route)⟩

/-- The finite center test can exclude every one-block source on a
cofinal family of actual terminals, with arbitrary original clock delay. -/
theorem cofinal (d k r K b N L H₀ : ℕ) (deep : 244≤d) (fee : 1<K) (bp : 0<b)
    (unit : ¬3∣b) (value : grade b=2) (absent : accepts false (b/K) b=false) :
    ∃ H≥H₀, ∃ w B C Z Y, L<w ∧ L<Y ∧ Y<B ∧ S B ∧ S C ∧
      ExactChain d k w B C Z ∧ Apart B N ∧ TerminalRun r Z Y ∧ Y ≡ b [MOD 3^(H+2)] ∧
      ∀ {c n m}, 0<c → K*c≤Y → ¬Route (word n m) c Y := by
  obtain ⟨H,hH,w,B,C,Z,Y,large,big,less,bs,cs,start,late,term,near,scope,short⟩ :=
    cofinal_short d k r b N L H₀ deep bp unit value
  refine ⟨H,hH,w,B,C,Z,Y,large,big,less,bs,cs,start,late,term,near,?_⟩
  intro c n m cp price path
  have two := (Nat.mul_le_mul_right c (show 2≤K from fee)).trans price
  have cheap : c<Y := by omega
  have count : TriplingPhysicalBitHorizonWords.odds (word n m)≤H := by
    rw [(word_counts n m).2];exact short cheap path
  obtain ⟨v,vp,center,_,ratio⟩ := OriginalGradeTwoInverseBarrier.pull bp scope near cp path count
  have transfer : (K*v)*Y≤b*Y := calc
    _ = K*(Y*v) := by ring
    _ ≤ K*(b*c) := Nat.mul_le_mul_left _ ratio
    _ = b*(K*c) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ price
  have cash := Nat.le_of_mul_le_mul_right transfer (bp.trans_le scope)
  have ok := (accepts_iff false (b/K) bp).mpr ⟨v,vp,(Nat.le_div_iff_mul_le (by omega)).mpr
    (by simpa only [Nat.mul_comm] using cash),by simp,n,m,center⟩
  rw [absent] at ok
  contradiction

#print axioms clear
#print axioms no_donor
#print axioms no_long
#print axioms cofinal_short
#print axioms bounded
#print axioms cofinal
end CollatzConjecture.OriginalOddEvenDonorCenterTransfer

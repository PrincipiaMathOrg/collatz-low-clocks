import Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockBarrier
import Collatz.Community.Ledger.OriginalSignedWallInverseClocks

/-! # Actual sparse ancestors of terminals missing both two-block donors

At three separated ternary precisions the possible short halving exponents
occupy disjoint intervals, whereas each endpoint fixes one exponent modulo
the common primitive-root order. At a precision missed by both endpoints,
a small cofactor on the two old address classes realizes the genuine sparse
ancestors. The physical binary grade grows with that precision.
-/
namespace CollatzConjecture.OriginalPositiveCenterTwoBlockSparseBarrier

open OriginalPositiveCenterTwoBlock (word word_counts)
open OriginalPositiveCenterTwoBlockBarrier (block_iff clock_bound)
open OriginalSinglePairReduction (upper)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open TriplingMersenneSupport (S)
open TriplingPhysicalBitHorizonWords (Route)
open private grade_centers upper_phase from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private grade_of_class entrance from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private ten dyadic from Collatz.Community.Ledger.OriginalSignedWallExitIterationRealization
open private outer_ok from Collatz.Community.Ledger.OriginalSignedWallTerminalClass
open private grade_congr cost from Collatz.Community.Ledger.OriginalSignedWallIteratedDelay
open private shifted_nine from Collatz.Community.Ledger.OriginalSignedWallIteration
open private prefix_replay from Collatz.Community.Ledger.OriginalSignedWallInverseClocks

/-- Necessary short halving exponent for a parent of at most 12H bits. -/
def Possible (a H : ℕ) := ∃ m≤12*H, 3^(H+1)∣a*2^m+1

private theorem possible_of_donor {H b Y C X a n m : ℕ} (sector : b=1 ∨ b=19)
    (scope : b≤Y) (near : Y ≡ b [MOD 3^(H+2)]) (size : Y≤2^(12*H))
    (positive : 0<C) (admitted : C%9=1) (smaller : C<Y)
    (side : (X=Y ∧ a=b) ∨ (X=upper Y ∧ a=upper b)) (path : Route (word n m) C X) :
    Possible a H := by
  have bp : 0<b := by omega
  have xp : Y≤X := by rcases side with ⟨rfl,_⟩|⟨rfl,_⟩;omega;unfold upper;omega
  have rich:=OriginalGradeTwoInverseBarrier.odd_cost sector scope near positive admitted smaller
    (side.imp And.left And.left) path
  rw [(word_counts n m).2] at rich
  obtain ⟨v,vp,ec,ex⟩:=block_iff.mp path
  have cp : 2^n≤C+1 := ec ▸ Nat.le_mul_of_pos_right _ vp
  have nbound:=(Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (cp.trans ((by omega : C+1≤Y).trans size))
  have tail:=clock_bound (smaller.trans_le xp) path
  refine ⟨m,by omega,?_⟩
  have target : X ≡ a [MOD 3^(H+1)] := by
    have short:=near.of_dvd (pow_dvd_pow 3 (by omega : H+1≤H+2))
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact short
    · exact upper_phase bp scope short
  have div : 3^(H+1)∣2^m*X+1 := ex ▸ (pow_dvd_pow 3 (by omega : H+1≤n)).trans (dvd_mul_right _ _)
  rw [Nat.mul_comm a]
  exact Nat.modEq_zero_iff_dvd.mp (((target.mul_left (2^m)).add_right 1).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr div))

private theorem exponent_eq {h i j : ℕ} (powers : 2^i ≡ 2^j [MOD 3^(h+1)])
    (left : i<2*3^h) (right : j<2*3^h) : i=j := by
  let u : (ZMod (3^(h+1)))ˣ := ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 3).pow_right _)
  have hu : (u : ZMod (3^(h+1)))=2 := ZMod.coe_unitOfCoprime _ _
  have eqn : u^i=u^j := by
    apply Units.ext
    rw [←ZMod.natCast_eq_natCast_iff] at powers
    simpa only [Units.val_pow_eq_pow_val,hu,Nat.cast_pow,Nat.cast_ofNat] using powers
  have mod:=pow_eq_pow_iff_modEq.mp eqn
  rw [show orderOf u=2*3^h from Monks.order_two_ternary h] at mod
  exact mod.eq_of_lt_of_lt left right

private theorem clock_floor {a H m : ℕ} (cap : a≤170) (deep : 16≤H)
    (condition : 3^(H+1)∣a*2^m+1) : H < m := by
  have large : 171*2^H<3^(H+1) := by
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le deep
    calc
      _=(171*2^16)*2^t := by rw [pow_add];ring
      _<3^17*2^t := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _≤3^17*3^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _=_ := by rw [←pow_add];congr 1;omega
  by_contra! small
  have size:=Nat.le_of_dvd (by positivity : 0<a*2^m+1) condition
  have cheap:=Nat.mul_le_mul cap (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) small)
  have : 0<(2:ℕ)^H := by positivity
  omega

private theorem exclusive {a h u v : ℕ} (cap : a≤170) (unit : ¬3∣a) (start : 16≤h)
    (base : h≤u) (gap : 12*u≤v) (period : 12*v<2*3^h) : ¬(Possible a u ∧ Possible a v) := by
  rintro ⟨⟨i,ic,iD⟩,⟨j,jc,jD⟩⟩
  have reduce {n m : ℕ} (hn : h≤n) (dv : 3^(n+1)∣a*2^m+1) : a*2^m+1 ≡ 0 [MOD 3^(h+1)] :=
    Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow 3 (by omega)).trans dv)
  have both:=Nat.ModEq.add_right_cancel' 1 ((reduce base iD).trans (reduce (by omega) jD).symm)
  have powEq:=Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr unit).pow_left _) both
  have eqn:=exponent_eq powEq (by omega) (by omega)
  have later:=clock_floor cap (by omega) jD
  omega

/-- At least one of h, 32h and 1024h excludes all short halving
exponents for both endpoint coefficients simultaneously. -/
theorem clear_precision (h b : ℕ) (deep : 244≤h) (sector : b=1 ∨ b=19) :
    ∃ H, (H=h ∨ H=32*h ∨ H=1024*h) ∧ ¬Possible b H ∧ ¬Possible (upper b) H := by
  have period : 12288*h<2*3^h := by
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 16≤h)
    clear deep
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show 16+(t+1)=16+t+1 by omega,pow_succ]
      omega
  have separate {a : ℕ} (cap : a≤170) (unit : ¬3∣a) :
      ¬(Possible a h ∧ Possible a (32*h)) ∧ ¬(Possible a h ∧ Possible a (1024*h)) ∧
        ¬(Possible a (32*h) ∧ Possible a (1024*h)) :=
    ⟨exclusive (h:=h) cap unit (by omega) (by omega) (by omega) (by omega),
     exclusive (h:=h) cap unit (by omega) (by omega) (by omega) (by omega),
     exclusive (h:=h) cap unit (by omega) (by omega) (by omega) (by omega)⟩
  have one:=separate (by omega : b≤170) (by rcases sector with rfl|rfl <;> decide)
  have two:=separate (by unfold upper;omega : upper b≤170) (by rcases sector with rfl|rfl <;> decide)
  classical
  by_cases a:Possible b h ∨ Possible (upper b) h
  · by_cases b':Possible b (32*h) ∨ Possible (upper b) (32*h)
    · exact ⟨1024*h,.inr (.inr rfl),by tauto⟩
    · exact ⟨32*h,.inr (.inl rfl),by tauto⟩
  · exact ⟨h,.inl rfl,by tauto⟩

private theorem odd_lift {t s : ℕ} (small : t<3^s) :
    ∃ w, Odd w ∧ w ≡ t [MOD 3^s] ∧ 3^s≤w ∧ w≤2^(2*(s+1)) := by
  let P:=3^s
  have od : Odd P := Odd.pow (by decide : Odd 3)
  have oddP := Nat.odd_iff.mp od
  have bounds {w} (fits : w≤3*P) : w≤2^(2*(s+1)) := calc
    _≤3*P := fits
    _=3^(s+1) := (pow_succ' ..).symm
    _≤(2^2)^(s+1) := Nat.pow_le_pow_left (by decide) _
    _=_ := (pow_mul ..).symm
  change t<P at small
  by_cases even : t%2=0
  · refine ⟨t+P,Nat.odd_iff.mpr (by omega),?_,by omega,bounds (by omega)⟩
    change (t+P)%P=t%P;simp
  · refine ⟨t+2*P,Nat.odd_iff.mpr (by omega),?_,by omega,bounds (by omega)⟩
    change (t+2*P)%P=t%P;simp

private theorem first_chain {d k s b w B C : ℕ} (precision : 11 ≤ s)
    (value : OriginalSignedWallIteration.grade b=10) (mass : B+6=2^d*w)
    (wall : OriginalReturnClockBarrier.Barrier B d) (first : OriginalSignedWallJointRank.Step B C)
    (addr : OriginalSignedWallTerminalClass.Address d k s b w) :
    ∃ Z, ExactChain d k w B C Z ∧ Z ≡ b [MOD 3^s] := by
  obtain ⟨Z,run,out⟩:=(OriginalSignedWallTerminalClass.exact_iff mass first).mp addr
  have residue : OriginalSignedWallIteration.centered Z ≡ OriginalSignedWallIteration.centered b [MOD 3^(10+1)] :=
    ((out.of_dvd (pow_dvd_pow 3 precision)).mul_left 7551629537).add_right 1747985061190
  have gradeZ:=grade_congr residue value
  have admit : Z%9=1 := (shifted_nine Z).mp ((cost Z 2).mpr (by omega))
  have stop : ¬∃ U, OriginalSignedWallIteration.Edge Z U := by
    rintro ⟨U,e⟩
    have run1 : OriginalSignedWallIteration.Run 1 Z U := .succ e (.zero U)
    have e:=run1.grade_balance;omega
  have binary : (C+6).factorization 2=23 := OriginalSignedWallChildGrade.chart_grade first.same_pair
  have dy : 2^8∣C+6 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : C+6≠0)).mpr (by omega)
  exact ⟨Z,⟨mass,wall,first,dy,run,admit,gradeZ,stop⟩,out⟩

private theorem final_binary {r Z Y : ℕ} (term : TerminalRun r Z Y) : Y ≡ 328092159 [MOD 2^30] := by
  have tail {n a b : ℕ} (run : OriginalSignedWallExitIteration.Run n a b)
      (initial : a ≡ 328092159 [MOD 2^30]) : b ≡ 328092159 [MOD 2^30] := by
    induction run with
    | zero => exact initial
    | succ edge _ ih => apply ih;rw [edge.shape.2];simp [OriginalSignedWallExitIteration.A,Nat.ModEq]
  have all:=term.run
  cases all with
  | succ edge rest => apply tail rest;rw [edge.shape.2];simp [OriginalSignedWallExitIteration.A,Nat.ModEq]

/-- Both nominal descent runs occur with prescribed lengths on actual sparse
parents, at a varying physical grade d=8H. Their final terminal has the
forced dyadic phase, the requested ternary center and no affordable
two-block ancestor of either arm at any independent clocks. -/
theorem genuine (k r N L h₀ b : ℕ) (sector : b=1 ∨ b=19) :
    ∃ H≥h₀, ∃ w B C Z Y, Odd w ∧ L<w ∧ L<B ∧ L<Y ∧ S B ∧ S C ∧
      ExactChain (8*H) k w B C Z ∧ Apart B (N+52) ∧ TerminalRun r Z Y ∧ Apart Y N ∧
      Y ≡ 328092159 [MOD 2^30] ∧ Y ≡ b [MOD 3^(H+2)] ∧
      ∀ {c X n m : ℕ}, 0<c → c%9=1 → c<Y → (X=Y ∨ X=upper Y) → ¬Route (word n m) c X := by
  let h:=244+N+L+h₀+24*(k+1)+19*(r+1)
  obtain ⟨H,oneOf,noL,noU⟩:=clear_precision h b (by dsimp only [h];omega) sector
  have room : 244+N+L+h₀+24*(k+1)+19*(r+1)≤H := by change h≤H;omega
  let d:=8*H
  let s:=H+2
  let p:=19*(r+1)+s
  let S₀:=24*(k+1)+p
  have high : 244≤d := by dsimp only [d];omega
  have prec : 3 ≤ s := by dsimp only [s];omega
  have wide : 11≤p := by dsimp only [p];omega
  have space : 2*(S₀+1)≤4*H := by dsimp only [S₀,p,s];omega
  have enough : h₀≤H := by omega
  obtain ⟨a,_,selG⟩:=OriginalSignedWallExitTerminalClass.address_class (r+1) s b
  obtain ⟨y,test,ph⟩:=OriginalSignedWallExitTerminalClass.exact_iff.mp ((selG a).mpr (Nat.ModEq.refl a))
  have g10:=ten (entrance test (grade_of_class prec (grade_centers sector) ph))
  obtain ⟨t,small,selF⟩:=OriginalSignedWallTerminalClass.address_class d k p a
  obtain ⟨w,odd,phase,wlo,cap⟩:=odd_lift small
  have raw:= (selF w).mpr phase
  have viable:=outer_ok wide g10 raw
  have wmax : w≤2^(4*H) := cap.trans (Nat.pow_le_pow_right (by decide) space)
  have wp:=odd.pos
  let B:=2^d*w-6
  have bigger:= Nat.le_mul_of_pos_right (2^d) wp
  have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 4≤d)
  change 16≤2^d at big
  have mass : B+6=2^d*w := Nat.sub_add_cancel (by omega)
  have bp : 0<B := by dsimp only [B];omega
  have inc : OriginalSignedWallCofactors.Incidence B := by unfold OriginalSignedWallCofactors.Incidence;rw [mass];exact viable
  obtain ⟨C,first⟩:=OriginalSignedWallJointRank.cone high mass wp
    (by simpa only [show d/2=4*H by dsimp only [d];omega] using wmax) inc
  have wall:=OriginalReturnClockBarrier.full bp high odd mass
  obtain ⟨Z,chain,source⟩:=first_chain wide g10 mass wall first raw
  obtain ⟨Y,terminal,near⟩:=(OriginalSignedWallExitTerminalClass.terminal_iff prec
    (grade_centers sector) (dyadic chain.run chain.dyadic)).mp ((selG Z).mpr source)
  have binary:=final_binary terminal
  have Ysmall : Y<B := (terminal.run.le.trans chain.run.le).trans_lt first.same_pair.smaller
  have size : Y≤2^(12*H) := calc
    _≤B := Ysmall.le
    _≤2^d*w := by dsimp only [B];omega
    _≤2^d*2^(4*H) := Nat.mul_le_mul_left _ wmax
    _=_ := by rw [←pow_add,show d+4*H=12*H by dsimp only [d];ring]
  have smallB : b<3^s := by
    have highPow:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) prec
    change 27≤3^s at highPow;omega
  have minY : 3^s≤Y := by
    by_contra! low
    have eq:=near.eq_of_lt_of_lt low smallB
    have prof:=terminal.profile
    omega
  have HL : H<3^s := (H.lt_pow_self (by decide : 1<(3:ℕ))).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp only [s];omega))
  have w1 : 3^s≤w := (Nat.pow_le_pow_right (by decide)
    (show s≤24*(k+1)+(19*(r+1)+s) by omega)).trans wlo
  have late : Apart B (N+52) := fun i hi j hj =>wall.apart i (by dsimp only [d];omega) j (by dsimp only [d];omega)
  refine ⟨H,enough,w,B,C,Z,Y,odd,by omega,by omega,by omega,first.parent_sparse,
    first.child_sparse,chain,late,terminal,(prefix_replay chain terminal).apart late,binary,near,?_⟩
  intro c X n m positive admitted cheaper arm path
  have scope : b≤Y := smallB.le.trans minY
  rcases arm with arm|arm
  · exact noL (possible_of_donor sector scope near size positive admitted cheaper (.inl ⟨arm,rfl⟩) path)
  · exact noU (possible_of_donor sector scope near size positive admitted cheaper (.inr ⟨arm,rfl⟩) path)

#print axioms clear_precision
#print axioms genuine
end CollatzConjecture.OriginalPositiveCenterTwoBlockSparseBarrier

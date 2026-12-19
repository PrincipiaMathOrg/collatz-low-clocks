import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Community.Ledger.TriplingExponentialColumns
import Collatz.Community.Ledger.TriplingExponentialColumnRefinement

/-! Two actual original-price precursor payments, the finite decision test and
its fixed witnesses on a finer ternary column inside every original column.
Uses the landed one-family reduction and the existing exponential lift. -/
namespace CollatzConjecture.TriplingOriginalFundedCore
open Function

theorem odd_run_exact (r w : ℕ) (positive : 0<w) :
    AllOddShortcutPrefix r (2^r*w-1) ∧
      shortcutStep^[r] (2^r*w-1)=3^r*w-1 := by
  have hp : 0<(2:ℕ)^r*w := by positivity
  have plus : 2^r*w-1+1=2^r*w := by omega
  have run := allOddShortcutPrefix_of_dvd_add_one (F:=r) (n:=2^r*w-1)
    (by rw [plus]; exact dvd_mul_right _ _)
  have eq := shortcutIterate_add_one_of_allOdd run
  rw [plus] at eq
  have ans : shortcutStep^[r] (2^r*w-1)+1=3^r*w := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^r)
    rw [eq]; ring
  exact ⟨run,by omega⟩

def paidVertex (B D H : ℕ) : ℕ := 2^H*((2^D*(6*B-1)+1)/3^H)-1

private theorem halves (D x : ℕ) : shortcutStep^[D] (2^D*x)=x := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [pow_succ,iterate_succ_apply,show 2^D*2*x=2*(2^D*x) by ring]
    simpa [shortcutStep] using ih

/-- A sufficient integer budget for the whole original 196609-interval.
Every pair of odd steps pays for one doubling; 35 further odd steps
pay for the initial factor of six and the original interval price. -/
theorem sufficient_gain {D H : ℕ} (room : 2*D+35≤H) :
    196609*6*2^D*2^H≤3^H := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le room
  rw [hr,pow_add 2 (2*D+35) r,pow_add 3 (2*D+35) r,
    pow_add 2 (2*D) 35,pow_add 3 (2*D) 35]
  have fixed : 196609*6*2^35≤(3:ℕ)^35 := by decide
  have var : (2:ℕ)^D*2^(2*D)≤3^(2*D) := by
    rw [pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  convert Nat.mul_le_mul (Nat.mul_le_mul fixed var)
    (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) r) using 1 <;> ring

/-- Exact original shortcut clocks and price for every valid congruence
meeting the integer slope budget. -/
theorem paid_route {B D H : ℕ} (bp : 0<B) (hp : 0<H)
    (gain : 196609*6*2^D*2^H≤3^H) (phase : 3^H ∣ 2^D*(6*B-1)+1) :
    let y := paidVertex B D H
    0<y ∧ 196609*y<B ∧ shortcutStep^[H+D] y=6*B-1 ∧
    shortcutStep^[H+D+1] y=9*B-1 := by
  let u := (2^D*(6*B-1)+1)/3^H
  have eqn : 3^H*u=2^D*(6*B-1)+1 := Nat.mul_div_cancel' phase
  have up : 0<u := by
    by_contra! f
    have uz : u=0 := Nat.eq_zero_of_le_zero f
    rw [uz,Nat.mul_zero] at eqn
    omega
  have pospow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hp
  have yplus : paidVertex B D H+1=2^H*u := Nat.sub_add_cancel (Nat.mul_pos (by positivity) up)
  have pos : 0<paidVertex B D H := by
    have h := Nat.mul_le_mul_right u pospow
    omega
  have head := (odd_run_exact H u up).2
  change shortcutStep^[H] (paidVertex B D H)=3^H*u-1 at head
  rw [eqn,Nat.add_sub_cancel] at head
  have orbit : shortcutStep^[H+D] (paidVertex B D H)=6*B-1 := by
    rw [Nat.add_comm H D,iterate_add_apply,head,halves]
  have small : 196609*(paidVertex B D H+1)≤B := by
    apply Nat.le_of_mul_le_mul_left (c:=3^H) _ (by positivity)
    have top : 2^D*(6*B-1)+1≤2^D*(6*B) := by
      have ident : 6*B=6*B-1+1 := by omega
      have same : 2^D*(6*B-1)+2^D=2^D*(6*B) := by
        exact (Nat.mul_succ ..).symm.trans (congrArg (fun x => 2^D*x) ident.symm)
      have one : 0<(2:ℕ)^D := by positivity
      omega
    calc
      _ = (196609*2^H)*(3^H*u) := by rw [yplus]; ring
      _ ≤ (196609*2^H)*(2^D*(6*B)) := Nat.mul_le_mul_left _ (eqn.trans_le top)
      _ = (196609*6*2^D*2^H)*B := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ gain
  have last : shortcutStep (6*B-1)=9*B-1 := by
    have odd : ¬Even (6*B-1) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_right odd]
    omega
  exact ⟨pos,by omega,orbit,by rw [iterate_succ_apply',orbit,last]⟩

/-- A positive paid point reaches the unmodified lower operand B along
the ordinary forward orbit. -/
theorem paid_lower {B D H : ℕ} (bp : 0<B) (room : 2*D+35≤H)
    (phase : 3^H ∣ 2^D*B+1) :
    ∃ y, 0<y ∧ 196609*y<B ∧ shortcutStep^[H+D] y=B := by
  let u := (2^D*B+1)/3^H
  have eq : 3^H*u=2^D*B+1 := Nat.mul_div_cancel' phase
  have up : 0<u := by
    by_contra! bad
    have uz : u=0 := Nat.eq_zero_of_le_zero bad
    rw [uz,Nat.mul_zero] at eq
    omega
  let y := 2^H*u-1
  have hpow : 2≤(2:ℕ)^H := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤H by omega)
  have ypos : 0<y := by
    dsimp only [y]
    have m := Nat.mul_le_mul_right u hpow
    omega
  have yp : y+1=2^H*u := Nat.sub_add_cancel (Nat.mul_pos (by positivity) up)
  have head := (odd_run_exact H u up).2
  change shortcutStep^[H] y=3^H*u-1 at head
  rw [eq,Nat.add_sub_cancel] at head
  have clock : shortcutStep^[H+D] y=B := by
    rw [Nat.add_comm H D,iterate_add_apply,head,halves]
  have top : 2^D*B+1 ≤ 6*2^D*B := by
    have pos : 0<2^D*B := Nat.mul_pos (by positivity) bp
    rw [Nat.mul_assoc]
    omega
  have gain := sufficient_gain room
  have low : 196609*(y+1)≤B := by
    apply Nat.le_of_mul_le_mul_left (c:=3^H) _ (by positivity)
    calc 3^H*(196609*(y+1)) = (196609*2^H)*(3^H*u) := by rw [yp]; ring
         _ ≤ (196609*2^H)*(6*2^D*B) := Nat.mul_le_mul_left _ (eq.trans_le top)
         _ = (196609*6*2^D*2^H)*B := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ gain
  exact ⟨y,ypos,by omega,clock⟩

end CollatzConjecture.TriplingOriginalFundedCore

namespace CollatzConjecture.TriplingPaidWordResidual
open Function

/-- Both ordinary inverse words have sufficient length to pay the original
integer multiplier and satisfy their own exact divisibility congruence. -/
def WordFunded (k : ℕ) : Prop :=
  (∃ D H : ℕ, 2*D+35≤H ∧ 3^H ∣ 2^D*(10+144*k)+1) ∧
  (∃ D H : ℕ, 2*D+35≤H ∧ 3^H ∣ 2^D*(6*(10+144*k)-1)+1)

/-- At a funded parent, all comparisons requested by the original bounded
one-family theorem for either actual endpoint have a strictly smaller parent. -/
theorem funded_step {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k : ℕ}
    (funded : WordFunded k)
    (earlier : ∀ j<k, P (10+144*j) ↔ P (9*(10+144*j)-1)) :
    (P (10+144*k) ↔ P 1) ∧ (P (9*(10+144*k)-1) ↔ P 1) := by
  let B := 10+144*k
  have bp : 0<B := by dsimp only [B]; omega
  obtain ⟨⟨D,H,room,phase⟩,⟨D',H',room',phase'⟩⟩ := funded
  obtain ⟨y,ypos,ypaid,yclock⟩ := TriplingOriginalFundedCore.paid_lower (B:=B) bp room phase
  obtain ⟨zpos,zpaid,_,zclock⟩ := TriplingOriginalFundedCore.paid_route (B:=B) bp
    (show 0<H' by omega) (TriplingOriginalFundedCore.sufficient_gain room') phase'
  have purchase (u : ℕ) (pu : 0<u) (cash : 196609*u<B) : P u↔P 1 := by
    apply OneFamilyReduction.invariant_below_of_profile214 hp u _ u pu le_rfl
    intro j bound
    apply earlier j
    dsimp only [B] at cash
    omega
  have low := TriplingExponentialColumns.labels hp (H+D) y
  rw [yclock] at low
  have high := TriplingExponentialColumns.labels hp (H'+D'+1) (TriplingOriginalFundedCore.paidVertex B D' H')
  rw [zclock] at high
  exact ⟨low.symm.trans (purchase y ypos ypaid), high.symm.trans (purchase _ zpos zpaid)⟩

/-- Any shortcut-invariant comparison problem reduces unconditionally to the
complement of the displayed word predicate by strong induction on the parent index. -/
theorem reduce_to_residual {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (residual : ∀ k, ¬WordFunded k → (P (10+144*k) ↔ P (9*(10+144*k)-1))) :
    ∀ k, P (10+144*k) ↔ P (9*(10+144*k)-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases money : WordFunded k
    · obtain ⟨low,high⟩ := funded_step hp money ih
      exact low.trans high.symm
    · exact residual k money

/-- The full Collatz conjecture is equivalent to the remaining original
comparisons. The word condition is solely a predicate on natural numbers. -/
theorem collatz_iff_word_residual :
    (∀ n, 0<n → ReachesOne n) ↔
    ∀ k, ¬WordFunded k → (ReachesOne (10+144*k) ↔ ReachesOne (9*(10+144*k)-1)) := by
  rw [OneFamilyReduction.collatz_iff_profile214]
  constructor
  · exact fun all k _ => all k
  · apply reduce_to_residual
    intro n
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm

#print axioms funded_step
#print axioms reduce_to_residual
#print axioms collatz_iff_word_residual
end CollatzConjecture.TriplingPaidWordResidual

namespace CollatzConjecture.TriplingPaidWordResidual

def wordTest (Z : ℕ) : Bool :=
  (List.range ((Z+1).log2+1)).any (fun D => decide (3^(2*D+35) ∣ 2^D*Z+1))

theorem wordTest_iff (Z : ℕ) :
    wordTest Z=true ↔ ∃ D H, 2*D+35≤H ∧ 3^H ∣ 2^D*Z+1 := by
  simp only [wordTest,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨D,_,yes⟩
    exact ⟨D,2*D+35,le_rfl,yes⟩
  · rintro ⟨D,H,le,yes⟩
    have minPower := (pow_dvd_pow 3 le).trans yes
    have small : 3^(2*D+35)≤2^D*Z+1 := Nat.le_of_dvd (by positivity) minPower
    have slope : 2^D*2^D ≤ 3^(2*D+35) := calc
      2^D*2^D = (2*2)^D := (mul_pow ..).symm
      _ ≤ (3^2)^D := Nat.pow_le_pow_left (by decide) D
      _ = 3^(2*D) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    have right : 2^D*Z+1≤2^D*(Z+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      have pos : 0<(2:ℕ)^D := by positivity
      omega
    have size := Nat.le_of_mul_le_mul_left (slope.trans (small.trans right)) (by positivity)
    have lim := (Nat.le_log2 (show Z+1≠0 by omega)).mpr size
    exact ⟨D,by omega,minPower⟩

def fundedTest (k : ℕ) : Bool := wordTest (10+144*k) && wordTest (6*(10+144*k)-1)

theorem fundedTest_iff (k : ℕ) : fundedTest k=true ↔ WordFunded k := by
  simp only [fundedTest,WordFunded,Bool.and_eq_true,wordTest_iff]

theorem collatz_iff_decidable_residual :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ k, fundedTest k=false →
      (ReachesOne (10+144*k) ↔ ReachesOne (9*(10+144*k)-1)) := by
  rw [collatz_iff_word_residual]
  refine forall_congr' (fun k => ?_)
  have eq : ¬WordFunded k ↔ fundedTest k=false := by rw [←fundedTest_iff]; cases fundedTest k <;> decide
  rw [eq]

#print axioms wordTest_iff
#print axioms collatz_iff_decidable_residual
end CollatzConjecture.TriplingPaidWordResidual

namespace CollatzConjecture.TriplingOriginalFundedCore
open TriplingTernaryFundingChoice TriplingTernaryRefinementLift

/-- The linear lower target has exactly two extra ternary digits of precision. -/
theorem lower_precision (s x y : ℕ) :
    (10+144*x ≡ 10+144*y [MOD 3^(s+2)]) ↔ x ≡ y [MOD 3^s] := by
  have scale : (3:ℕ)^(s+2) = 9*3^s := by rw [pow_add]; ring
  have cop : Nat.Coprime (3^s) 16 := (by decide : Nat.Coprime 3 16).pow_left _
  rw [scale,Nat.ModEq.add_iff_left (Nat.ModEq.refl 10),show 144*x=9*(16*x) by ring,
    show 144*y=9*(16*y) by ring,Nat.ModEq.mul_left_cancel_iff' (by decide : 9≠0)]
  exact ⟨Nat.ModEq.cancel_left_of_coprime cop,fun h => h.mul_left _⟩

/-- Every prescribed lower column has a fully characterized funded subcolumn. -/
theorem column (s k₀ : ℕ) :
    ∃ D H r : ℕ, D<6*3^s ∧ s+2≤H ∧ 2*D+35≤H ∧ r<3^(H-2) ∧ r≡k₀ [MOD 3^s] ∧
      ∀ k, (3^H ∣ 2^D*(10+144*k)+1 ↔ k≡r [MOD 3^(H-2)]) := by
  obtain ⟨D,bound,coarse⟩ := TriplingTernaryFundingChoice.exists_coarse s (10+144*k₀)
    (by intro h; obtain ⟨a,eq⟩ := h; omega)
  let H := max (s+2) (2*D+35)
  have hs : s+2≤H := le_max_left _ _
  have hD : 2*D+35≤H := le_max_right _ _
  obtain ⟨r,small,compatible,phase⟩ := TriplingTernaryRefinementLift.lift
    (fun k => 10+144*k) lower_precision hs coarse
  exact ⟨D,H,r,bound,hs,hD,small,compatible,phase⟩

def oddLength (m : ℕ) : ℕ := 36*3^m+35

/-- Interpolate the physical price seed at multiples of three so the
previous two-digit lifting theorem applies with its original precision. -/
private def W (x : ℕ) : ℕ := 59+9*(32*x)

private theorem prec (n x y : ℕ) : W x ≡ W y [MOD 3^(n+2)] ↔ x ≡ y [MOD 3^n] := by
  have eq : (3:ℕ)^(n+2)=9*3^n := by rw [pow_add]; ring
  rw [eq,W,W]
  have cop := (by decide : Nat.Coprime 3 32).pow_left n
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.mul_left_cancel' (by decide : (9:ℕ) ≠ 0) (Nat.ModEq.add_left_cancel' 59 h))
  · intro h
    exact ((h.mul_left 32).mul_left' 9).add_left 59

private theorem seed (k : ℕ) : W (3*k)=6*(10+144*k)-1 := by unfold W; omega

/-- For every original parent k₀ and initial ternary precision m,
choose fewer than 18·3^m doublings. The funding congruence then selects
exactly one finer k-class at the height-independent odd length oddLength m. -/
theorem exact_funded_parent_column (m k₀ : ℕ) :
    ∃ D r, D<18*3^m ∧ 2*D+35≤oddLength m ∧ r<3^(oddLength m-3) ∧
      r ≡ k₀ [MOD 3^m] ∧ ∀ k, 3^(oddLength m) ∣ 2^D*(6*(10+144*k)-1)+1 ↔
        k ≡ r [MOD 3^(oddLength m-3)] := by
  let H := oddLength m
  have fit : m+3≤H := by
    have h := Nat.lt_pow_self (by decide : 1<3) (n:=m)
    dsimp [H,oddLength]; omega
  have unit : ¬3∣W (3*k₀) := by unfold W; omega
  obtain ⟨D,leD,con⟩ := exists_coarse (m+1) (W (3*k₀)) unit
  have bound : D<18*3^m := by rw [pow_succ] at leD; omega
  obtain ⟨u,cap,old,hit⟩ := lift W prec (s:=m+1) (b:=H) (by omega) con
  have mult : 3∣u := by
    have h := old.of_dvd (pow_dvd_pow 3 (show 1 ≤ m + 1 by omega))
    change u%3=(3*k₀)%3 at h
    exact Nat.dvd_of_mod_eq_zero (by simpa using h)
  obtain ⟨r,ur⟩ := mult
  have hi : 3^(H-2)=3*3^(H-3) := by rw [show H-2=(H-3)+1 by omega,pow_succ,Nat.mul_comm]
  have lo : (3:ℕ)^(m+1)=3*3^m := by rw [pow_succ,Nat.mul_comm]
  rw [ur,hi] at cap
  rw [ur,lo] at old
  refine ⟨D,r,bound,by dsimp [oddLength]; omega,by change r<3^(H-3); omega,
    Nat.ModEq.mul_left_cancel' (by decide : (3:ℕ) ≠ 0) old,?_⟩
  intro k
  have h := hit (3*k)
  rw [seed,ur,hi,Nat.ModEq.mul_left_cancel_iff' (by decide : 3≠0)] at h
  exact h

end CollatzConjecture.TriplingOriginalFundedCore

namespace CollatzConjecture.TriplingWordFundedInterior
open TriplingOriginalFundedCore TriplingPaidWordResidual

/-- Both certificates use the same fixed words throughout one finer ternary
column; the initial ternary cylinder and its accuracy are arbitrary. -/
theorem fixed_words (m k₀ : ℕ) :
    ∃ h r D H F J, m ≤ h ∧ r ≡ k₀ [MOD 3^m] ∧
    2*D+35≤H ∧ 2*F+35≤J ∧ ∀ k, k ≡ r [MOD 3^h] →
      3^H∣2^D*(10+144*k)+1 ∧ 3^J∣2^F*(6*(10+144*k)-1)+1 := by
  obtain ⟨F,u,_,upperRoom,_,coarse,upper⟩ := exact_funded_parent_column m k₀
  let n := oddLength m-3
  have mn : m≤n := by
    have exp := Nat.lt_pow_self (by decide : 1<3) (n:=m)
    dsimp [n,oddLength]; omega
  obtain ⟨D,H,r,_,fit,lowerRoom,_,prev,lower⟩ := TriplingOriginalFundedCore.column n u
  refine ⟨H-2,r,D,H,F,oddLength m,by omega,(prev.of_dvd (pow_dvd_pow 3 mn)).trans coarse,
    lowerRoom,upperRoom,?_⟩
  intro k last
  have atU : k ≡ u [MOD 3^n] := (last.of_dvd (pow_dvd_pow 3 (by omega : n≤H-2))).trans prev
  exact ⟨(lower k).mpr last,(upper k).mpr atU⟩

theorem dense_words (m k₀ : ℕ) :
    ∃ h r, m ≤ h ∧ r ≡ k₀ [MOD 3^m] ∧ ∀ k, k ≡ r [MOD 3^h] → WordFunded k := by
  obtain ⟨h,r,D,H,F,J,hr,phase,dr,fr,words⟩ := fixed_words m k₀
  exact ⟨h,r,hr,phase,fun k hk => ⟨⟨D,H,dr,(words k hk).1⟩,⟨F,J,fr,(words k hk).2⟩⟩⟩

/-- Every explicitly funded parent has a whole ternary neighbourhood with
the same two words. The complement is closed and has empty interior. -/
theorem open_words {a : ℕ} (hit : WordFunded a) :
    ∃ h, ∀ k, k ≡ a [MOD 3^h] → WordFunded k := by
  obtain ⟨⟨D,H,room,low⟩,⟨F,J,fits,high⟩⟩ := hit
  refine ⟨max H J,?_⟩
  intro k same
  have l := (same.of_dvd (pow_dvd_pow 3 (le_max_left H J))).mul_left 144
  have u := (same.of_dvd (pow_dvd_pow 3 (le_max_right H J))).mul_left 864
  have seed (x : ℕ) : 6*(10+144*x)-1=59+864*x := by omega
  refine ⟨⟨D,H,room,Nat.modEq_zero_iff_dvd.mp
    (((((l.add_left 10).mul_left (2^D)).add_right 1)).trans (Nat.modEq_zero_iff_dvd.mpr low))⟩,?_⟩
  refine ⟨F,J,fits,?_⟩
  rw [seed] at high ⊢
  exact Nat.modEq_zero_iff_dvd.mp
    ((((u.add_left 59).mul_left (2^F)).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr high))


/-- The witnesses at a funded point are fixed throughout its neighborhood. -/
theorem same_words_near {a : ℕ} (hit : fundedTest a=true) :
    ∃ h D H F J, 2*D+35≤H ∧ 2*F+35≤J ∧ ∀ k, k ≡ a [MOD 3^h] →
      3^H∣2^D*(10+144*k)+1 ∧ 3^J∣2^F*(6*(10+144*k)-1)+1 := by
  obtain ⟨⟨D,H,room,low⟩,⟨F,J,fit,high⟩⟩ := (fundedTest_iff a).mp hit
  refine ⟨max H J,D,H,F,J,room,fit,?_⟩
  intro k same
  have l := (same.of_dvd (pow_dvd_pow 3 (le_max_left H J))).mul_left 144
  have u := (same.of_dvd (pow_dvd_pow 3 (le_max_right H J))).mul_left 864
  have seed (x : ℕ) : 6*(10+144*x)-1=59+864*x := by omega
  constructor
  · exact Nat.modEq_zero_iff_dvd.mp
      (((((l.add_left 10).mul_left (2^D)).add_right 1)).trans (Nat.modEq_zero_iff_dvd.mpr low))
  · rw [seed] at high ⊢
    exact Nat.modEq_zero_iff_dvd.mp
      ((((u.add_left 59).mul_left (2^F)).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr high))

#print axioms fixed_words
#print axioms open_words
#print axioms same_words_near
end CollatzConjecture.TriplingWordFundedInterior

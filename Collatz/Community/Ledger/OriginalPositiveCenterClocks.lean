import Collatz.Community.Ledger.OriginalPositiveCenterOrbits
import Collatz.Ledger.SignedShortcutClock

/-! # Forward clocks at a positive terminal center

The terminal supplies the full binary address of each parent arm for
thirty steps. Both arms on this address have a positive projected
numerator at the center. A reverse certificate eliminates every source
below the parent on a sufficiently precise ternary refinement.
-/
namespace CollatzConjecture.OriginalPositiveCenterReverse

open Function
open TriplingPhysicalBitHorizonWords (Route odds odds_le itinerary)
open OriginalSignedWallExitIteration (Run TerminalRun)
open private route_append odds_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private line positive_upper from Collatz.Community.Ledger.OriginalSignedWallSingleChild
local notation "T" => shortcutStep

def arm (a : Bool) (y : ℕ) : ℕ := if a then 9*y-1 else y

private def feed (a : Bool) : ℕ := if a then 1355769307 else 35532029465

set_option maxRecDepth 10000 in
private theorem parent_affine (a : Bool) {y : ℕ} (binary : y%2^30=328092159) :
    2^30*T^[30] (arm a y)=3^(degree a)*y+feed a := by
  have eqn : y=328092159+2^30*(y/2^30) := by
    have h:=Nat.mod_add_div y (2^30)
    rw [binary] at h
    exact h.symm
  let t:=y/2^30
  change y=328092159+2^30*t at eqn
  rw [eqn]
  cases a with
  | false =>
    change 2^30*T^[30] (328092159+2^30*t)=3^22*(328092159+2^30*t)+35532029465
    rw [line (by decide +kernel : 2^30∣2^30),show T^[30] 328092159=9588785129 by decide +kernel,
      show shortcutSlope 30 328092159*(2^30/2^30)=3^22 by decide +kernel]
    ring
  | true =>
    change 2^30*T^[30] (9*(328092159+2^30*t)-1)=3^19*(328092159+2^30*t)+1355769307
    rw [positive_upper (by decide : 0<328092159),line (by decide +kernel : 2^30∣9*2^30),
      show T^[30] (9*328092159-1)=355140190 by decide +kernel,
      show shortcutSlope 30 (9*328092159-1)*(9*2^30/2^30)=3^19 by decide +kernel]
    ring

private theorem source_form (s : Bool) {y e : ℕ} (binary : y%2^30=328092159)
    (ternary : y ≡ base s [MOD 3^e]) : ∃ z, y=base s+2^(cut s)*3^e*z := by
  have low : y ≡ 328092159 [MOD 2^30] := binary
  have small : cut s≤30 := by cases s <;> decide
  have addr : y ≡ base s [MOD 2^(cut s)] := (low.of_dvd (pow_dvd_pow 2 small)).trans
    (by cases s <;> decide +kernel)
  have both : y ≡ base s [MOD 2^(cut s)*3^e] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)).mp ⟨addr,ternary⟩
  have germ : 328092159≤y := binary ▸ Nat.mod_le ..
  have bs : base s≤328092159 := by cases s <;> decide
  exact (Nat.modEq_iff_exists_eq_add (bs.trans germ)).mp both.symm

private theorem root_balance (s a : Bool) : 2^(cut s)*initial s a=3^(degree a)*base s+feed a := by
  cases s <;> cases a <;> decide +kernel

/-- Arrival at clock thirty. Only two further ternary digits beyond the
child word's actual odd count are needed. -/
theorem at_thirty (s a : Bool) {y c : ℕ} {w : List Bool}
    (binary : y%2^30=328092159) (ternary : y ≡ base s [MOD 3^(odds w+2)])
    (cp : 0<c) (ad : c%9=1) (path : Route w c (T^[30] (arm a y))) : y≤c := by
  by_contra! cheap
  obtain ⟨z,form⟩:=source_form s binary ternary
  have small : cut s≤30 := by cases s <;> decide
  have full : 2^(cut s)*2^(30-cut s)=2^30 := by rw [←pow_add,Nat.add_sub_of_le small]
  have affine:=parent_affine a binary
  have target : 2^(30-cut s)*T^[30] (arm a y)=initial s a+3^(degree a+odds w+2)*z := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(cut s))
    rw [←Nat.mul_assoc,full,affine,form,Nat.mul_add,Nat.mul_add,root_balance]
    rw [pow_add,pow_add,pow_add]
    ring
  apply reduce (orbit_cost s a) (certificate s a) (by simp) path cp ad cheap target
  simpa only [Nat.add_zero] using form

private theorem actual_word (j y : ℕ) : ∃ w : List Bool, w.length=j ∧ Route w y (T^[j] y) := by
  induction j generalizing y with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ j ih =>
    rw [iterate_succ_apply]
    obtain ⟨w,len,path⟩:=ih (T y)
    by_cases e : Even y
    · refine ⟨false::w,by simp [len],T y,?_,path⟩
      rw [shortcutStep,ite_eq_left e]
      rw [Nat.even_iff] at e
      omega
    · refine ⟨true::w,by simp [len],T y,?_,path⟩
      rw [shortcutStep,ite_eq_right e]
      rw [Nat.even_iff] at e
      omega

/-- For arbitrary earlier parent clocks, the precision cost is the number
of odd steps in the connecting suffix, plus two digits for admission. -/
theorem within_thirty (s a : Bool) {y c k : ℕ} {w : List Bool}
    (binary : y%2^30=328092159) (clock : k≤30)
    (ternary : y ≡ base s [MOD 3^(odds w+shortcutOddCount (30-k) (T^[k] (arm a y))+2)])
    (cp : 0<c) (ad : c%9=1) (path : Route w c (T^[k] (arm a y))) : y≤c := by
  obtain ⟨tail,len,walk⟩:=actual_word (30-k) (T^[k] (arm a y))
  have cost_tail:=(itinerary walk).2
  rw [len] at cost_tail
  have t : T^[30-k] (T^[k] (arm a y))=T^[30] (arm a y) := by rw [←iterate_add_apply,Nat.sub_add_cancel clock]
  rw [t] at walk
  apply at_thirty s a binary (w:=w++tail) _ cp ad
    ((route_append w tail c _).mpr ⟨_,path,walk⟩)
  rwa [odds_append,←cost_tail]

/-- Exact numbers of odd steps of the two parents on their full binary address. -/
def parentOdds (a : Bool) : ℕ := if a then 17 else 22

set_option maxRecDepth 10000 in
theorem parent_count (a : Bool) {y : ℕ} (binary : y%2^30=328092159) :
    shortcutOddCount 30 (arm a y)=parentOdds a := by
  obtain ⟨t,form⟩ : ∃ t, y=328092159+2^30*t := by
    refine ⟨y/2^30,?_⟩
    have h:=Nat.mod_add_div y (2^30)
    rw [binary] at h
    exact h.symm
  rw [form]
  apply Nat.pow_right_injective (by decide : 2≤(3:ℕ))
  change 3^(shortcutOddCount 30 (arm a (328092159+2^30*t)))=3^(parentOdds a)
  rw [←shortcutSlope_eq_three_pow]
  cases a with
  | false =>
    change shortcutSlope 30 (328092159+2^30*t)=3^22
    rw [shortcutSlope_add_pow]
    decide +kernel
  | true =>
    change shortcutSlope 30 (9*(328092159+2^30*t)-1)=3^17
    rw [positive_upper (by decide : 0<328092159),show 9*2^30*t=2^30*(9*t) by ring,shortcutSlope_add_pow]
    decide +kernel

/-- On the lower arm N+24 ternary digits suffice, and on the upper arm N+19
suffice, simultaneously for all thirty-one parent clocks. -/
theorem word_cost (s a : Bool) {y c N k : ℕ} {w : List Bool}
    (binary : y%2^30=328092159) (clock : k≤30)
    (ternary : y ≡ base s [MOD 3^(N+parentOdds a+2)])
    (cp : 0<c) (ad : c%9=1) (cheap : c<y) (path : Route w c (T^[k] (arm a y))) : N<odds w := by
  by_contra! small
  have sum:=shortcutOddCount_add k (30-k) (arm a y)
  rw [Nat.add_sub_of_le clock,parent_count a binary] at sum
  exact cheap.not_ge (within_thirty s a binary clock (ternary.of_dvd (pow_dvd_pow 3 (by omega))) cp ad path)

/-- Actual ordinary clocks, with no bound on the number of child halvings. -/
theorem independent_cost (s a : Bool) {y c N k j : ℕ}
    (binary : y%2^30=328092159) (clock : k≤30)
    (ternary : y ≡ base s [MOD 3^(N+parentOdds a+2)])
    (cp : 0<c) (ad : c%9=1) (cheap : c<y) (hit : T^[j] c=T^[k] (arm a y)) :
    N<shortcutOddCount j c := by
  obtain ⟨w,len,walk⟩:=actual_word j c
  have count:=(itinerary walk).2
  rw [len] at count
  rw [hit] at walk
  exact (word_cost s a binary clock ternary cp ad cheap walk).trans_eq count.symm

/-- The endpoint of every nonempty second descent run has the binary
address used in the reverse certificate. -/
theorem terminal_binary {r z y : ℕ} (p : TerminalRun r z y) : y%2^30=328092159 := by
  suffices ∀ {n x Y}, Run n x Y → 0<n → Y%2^30=328092159 from this p.run (by omega)
  intro n x Y run
  induction run with
  | zero => omega
  | @succ r x z y e tail ih =>
    intro _
    cases r with
    | zero =>
      cases tail
      have form:=e.shape.2
      rw [form,Nat.add_mul_mod_self_left]
      decide
    | succ r => exact ih (by omega)

/-- Both increasingly precise inverse obstructions occur at genuine cofinal
terminals of any prescribed two descent runs and outer meeting delay. -/
theorem cofinal (s : Bool) (d k r N delay L : ℕ) (deep : 244≤d) :
    ∃ w>L, Odd w ∧ ∃ B C Z Y, L<B ∧ OriginalSignedWallIteration.ExactChain d k w B C Z ∧
      OriginalSignedWallFixedGradeDelay.Apart B delay ∧ TerminalRun r Z Y ∧ L<Y ∧
      Y%2^30=328092159 ∧ Y ≡ base s [MOD 3^(N+24)] ∧
      ∀ (a : Bool) (i j c : ℕ), i≤30 → 0<c → c%9=1 → c<Y →
        T^[j] c=T^[i] (arm a Y) → N<shortcutOddCount j c := by
  have sector : base s=1 ∨ base s=19 := by cases s <;> decide
  obtain ⟨w,large,odd,B,C,Z,Y,bLarge,chain,apart,run,yLarge,addr,_⟩:=
    OriginalGradeTwoInverseBarrier.cofinal d k r (N+19) delay L (base s) deep sector
  have binary:=terminal_binary run
  have tern : Y ≡ base s [MOD 3^(N+24)] := by simpa only [Nat.add_assoc] using addr
  refine ⟨w,large,odd,B,C,Z,Y,bLarge,chain,apart,run,yLarge,binary,tern,?_⟩
  intro a i j c clock cp ad cheap hit
  have room : N+parentOdds a+2≤N+24 := by cases a <;> simp only [parentOdds,ite_true,ite_false,Bool.false_eq_true] <;> omega
  exact independent_cost s a binary clock (tern.of_dvd (pow_dvd_pow 3 room)) cp ad cheap hit

#print axioms within_thirty
#print axioms independent_cost
#print axioms cofinal
end CollatzConjecture.OriginalPositiveCenterReverse

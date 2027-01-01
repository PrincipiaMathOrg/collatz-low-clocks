import Collatz.Community.Ledger.OriginalPrimitiveTwoSeparatedBlock

/-! # Request-table addresses of the two successive original reductions

The binary parts of the outer and middle labels are fixed by their affine
progressions. The ternary address of the block intercept fixes the missing
five ternary digits of the innermost label.
-/
namespace CollatzConjecture.OriginalPrimitiveTwoAddresses

open Filter Function OriginalPrimitiveTwoContacts
open OriginalPrimitiveTwoCenter (center)
open OriginalPrimitiveTwoMeetingBarrier (Separated)
open OriginalCenteredReturnFamily (Block origin parent)
open TriplingFullHorizonResidual (Residual4)
open WidePaidDiophantine (CZRational23)
open WidePaidProgression (stride)
open private apply_rule from Collatz.Community.Ledger.OriginalPrimitiveTwoSeparatedBlock
open private twice bound_terminal from Collatz.Community.Ledger.OriginalPrimitiveTwoResidual
set_option Elab.async false

abbrev modulus : ℕ := 573308928

private theorem period_outer (r k : ℕ) : B (r+243*k) ≡ B r [MOD 3^21] := by
  rw [show B (r+243*k)=B r+3^21*(2^45*k) by unfold B; ring]
  exact Nat.add_modulus_mul_modEq_iff.mpr rfl

private theorem period_inner (r k : ℕ) : D (r+243*k) ≡ D r [MOD modulus] := by
  rw [show D (r+243*k)=D r+modulus*(2^49*k) by unfold D modulus; ring]
  exact Nat.add_modulus_mul_modEq_iff.mpr rfl

private theorem table : ∀ r : Fin 243, B r.val ≡ center [MOD 3^21] →
    D r.val ≡ 63819802 [MOD modulus] := by decide +kernel

theorem fixed (v : ℕ) : B v ≡ 55659178 [MOD modulus] ∧ C v ≡ 529485850 [MOD modulus] := by
  change (632988715690+(2^45*3^16)*v)%573308928=55659178%573308928 ∧
    (592757608474+(2^56*3^9)*v)%573308928=529485850%573308928
  norm_num
  omega

theorem inner {v : ℕ} (address : B v ≡ center [MOD 3^21]) : D v ≡ 63819802 [MOD modulus] := by
  let r : Fin 243 := ⟨v%243,Nat.mod_lt _ (by decide)⟩
  have outer := period_outer (v%243) (v/243)
  have inside := period_inner (v%243) (v/243)
  rw [Nat.mod_add_div] at outer inside
  exact inside.trans (table r (outer.symm.trans address))

theorem member_phase {W : ℕ→Prop} {a h m : ℕ} (depth : h ≤ 10*m-1) (block : Block a W m) (t : ℕ) :
    parent a W m t ≡ a [MOD 3^h] := by
  let A:=origin a W m
  have near : A ≡ a [MOD 3^(10*m-1)] := (OriginalCenteredReturnFamily.origin_spec block).2.1
  have step : parent a W m t ≡ A [MOD 3^(10*m-1)] := by
    change A+stride m*t ≡ A [MOD 3^(10*m-1)]
    rw [show A+stride m*t=A+3^(10*m-1)*(2^(1000*m+109)*t) by unfold stride; ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr rfl
  exact (step.trans near).of_dvd (pow_dvd_pow _ depth)

/-- Passing down one primitive edge costs seven ternary digits. -/
theorem child_phase {P C p c h : ℕ} (pair : 2187*C+482=2048*P) (reference : 2187*c+482=2048*p)
    (near : P ≡ p [MOD 3^(h+7)]) : C ≡ c [MOD 3^h] := by
  have scaled : 2187*C+482 ≡ 2187*c+482 [MOD 2187*3^h] := by
    rw [pair,reference,show 2187*3^h=3^(h+7) by rw [pow_add];ring]
    exact near.mul_left 2048
  exact Nat.ModEq.mul_left_cancel' (by decide : 2187≠0) (Nat.ModEq.add_right_cancel' 482 scaled)

/-- Both paid edges, all three fourth-residual memberships and all three
independent clock exclusions are witnessed at the same ternary address. -/
structure AtCenter (v a h : ℕ) : Prop where
  first : Edge (B v) (C v) 45
  second : Edge (C v) (D v) 56
  residual : Residual4 (B v) ∧ Residual4 (C v) ∧ Residual4 (D v)
  squares : Separated (B v) ∧ Separated (C v) ∧ Separated (D v)
  address : B v ≡ a [MOD 3^h]
  window : ∃ m : ℕ, 10 ≤ m ∧ (B v).log2+1≤1251*m ∧ OriginalTwelveJointResidual.NoUpper (B v) (2000*m)
  reserve : ∃ g : ℕ, (B v).log2+1≤1251*g ∧
    2^(1000*g+64) ∣ shortcutStep^[47] (OriginalRowZeroInheritedCallback.rowSource (B v))+1

abbrev Triple (v : ℕ) := AtCenter v center 21

theorem cofinal_from {a u k₀ : ℕ} (seed : B u=a+3^16*k₀) (positive : 0<a)
    (transient : OriginalTransientShortPath.Transient (9*a-1))
    (free : OriginalTransientShortPath.SeedFree (9*a-1))
    (cz : CZRational23) (L h : ℕ) : ∃ v, L<D v ∧ AtCenter v a h := by
  have blocks:=OriginalPrimitiveTwoSeparatedBlock.blocks_from seed
  obtain ⟨m₀,after⟩:=Filter.eventually_atTop.mp blocks
  let K:=max (4*L+h+10) m₀
  obtain ⟨m,above,t,ht,big,_,no,⟨v,eqn,first,second,rb,rc,rd⟩,sq,reserve⟩:=
    OriginalCenteredReturnFamily.witness cz (a:=a) (W:=OriginalPrimitiveTwoSeparatedBlock.Physical)
      (G:=OriginalPrimitiveTwoSeparatedBlock.Joint) positive transient free blocks apply_rule K
  have old : m₀ ≤ m := (le_max_right (4*L+h+10) m₀).trans above.le
  have size : 4*L+h+10 ≤ m := (le_max_left (4*L+h+10) m₀).trans above.le
  have phase:=member_phase (by omega : h ≤ 10*m-1) (after m old) t
  have cap:=((OriginalCenteredReturnFamily.origin_spec (after m old)).2.2 t ht).1
  rw [eqn] at phase big cap no
  have outer : 4*L<B v := lt_of_le_of_lt (by dsimp only [K];omega) big
  exact ⟨v,bound_terminal outer (twice first.balance first.large) (twice second.balance second.large),
    ⟨first,second,⟨rb,rc,rd⟩,sq v eqn,phase,⟨m,by omega,cap,no⟩,reserve v eqn⟩⟩

theorem cofinal_at {a k₀ : ℕ} (seed : b₀=a+3^16*k₀) (positive : 0<a)
    (transient : OriginalTransientShortPath.Transient (9*a-1))
    (free : OriginalTransientShortPath.SeedFree (9*a-1))
    (cz : CZRational23) (L h : ℕ) : ∃ v, L<D v ∧ AtCenter v a h :=
  cofinal_from (u:=0) (by simpa only [B,Nat.mul_zero,Nat.add_zero] using seed)
    positive transient free cz L h

theorem cofinal (cz : CZRational23) (L : ℕ) : ∃ v, L<D v ∧ Triple v :=
  cofinal_at (k₀:=14703) (by decide +kernel) (by decide +kernel) OriginalPrimitiveTwoCenter.transient
    OriginalPrimitiveTwoCenter.seed_free cz L 21

#print axioms fixed
#print axioms inner
#print axioms child_phase
#print axioms cofinal_from
#print axioms cofinal
end CollatzConjecture.OriginalPrimitiveTwoAddresses

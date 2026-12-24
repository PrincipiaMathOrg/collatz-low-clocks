import Collatz.Community.Ledger.Row314CompFiveVariableClock
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.HeightOneOddUnitWords

private theorem along {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

/-- The same physical clock removes the two-part from all positive coefficients. -/
theorem remove (d g w : ℕ) (hg : 0<g) (hw : 0<w) :
    shortcutStep^[d] (g*(2^d*w)-1) = g*(3^d*w)-1 := by
  have h:=(Row314CompFiveVariableClock.twin d (g*w) (Nat.mul_pos hg hw)).1
  rw [show g*(2^d*w)=2^d*(g*w) by ring,show g*(3^d*w)=3^d*(g*w) by ring]
  exact h

/-- A test of the whole array of invariant labels needs only the positive odd units.
Any caller-priced hypotheses remain available at the initial value. -/
theorem odd_iff {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (test : (ℕ→Prop)→Prop) :
    (∀ u : ℕ, 0<u → test (fun g=>P (g*u-1))) ↔
    (∀ w : ℕ, Odd w → test (fun g=>P (g*w-1))) := by
  constructor
  · intro all w odd
    apply all;rcases odd with ⟨n,e⟩;omega
  · intro paid u pos
    obtain ⟨d,b,odd,eqn⟩:=Nat.exists_eq_two_pow_mul_odd (show u≠0 by omega)
    have hb : 0<b := by rcases odd with ⟨s,e⟩;omega
    have hw : Odd (3^d*b) := ((by decide : Odd (3:ℕ)).pow).mul odd
    have same : (fun g : ℕ=> P (g*u-1))=(fun g : ℕ=>P (g*(3^d*b)-1)) := by
      funext g
      rcases Nat.eq_zero_or_pos g with zero|positive
      · simp [zero]
      · apply propext
        have e:=along inv d (g*u-1)
        rw [eqn,remove d g b positive hb] at e
        exact eqn.symm ▸ e
    rw [same]
    exact paid _ hw

/-- A finite odd-residue test can be supplied by verified affine words on each lift. -/
theorem residues {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (test : (ℕ→Prop)→Prop)
    (k : ℕ) (on_residue : ∀ r : ℕ, r<2*(2^k) → r%2=1 → ∀ j : ℕ,
      test (fun g=>P (g*(r+2*(2^k)*j)-1))) :
    ∀ u : ℕ, 0<u → test (fun g=>P (g*u-1)) := by
  apply (odd_iff inv test).mpr
  intro w odd
  let m := 2*(2^k)
  have hm : 0 < m := by dsimp [m];positivity
  have ep : w%m+m*(w/m)=w := Nat.mod_add_div w m
  have even : m*(w/m)=2*(2^k*(w/m)) := by dsimp [m];ring
  have unit : w%m%2=1 := by rcases odd with ⟨v,e⟩;omega
  have p:=on_residue (w%m) (Nat.mod_lt _ hm) unit (w/m)
  change test (fun g=>P (g*(w%m+m*(w/m))-1)) at p
  rwa [ep] at p

/-- Two positive unit classes give an actual three-way physical meeting after
eight more steps, independently of the two-adic valuation. -/
theorem common_eight (w : ℕ) (good : w%256=147 ∨ w%256=185) :
    shortcutStep^[8] (w-1)=shortcutStep^[8] (3*w-1) ∧
    shortcutStep^[8] (3*w-1)=shortcutStep^[8] (9*w-1) := by
  rcases good with c|c
  · let j:=w/256
    have place : w=147+256*j := by dsimp [j];omega
    have a0 := Row314AffineWordReplay.sound 8 146 256 47 81 (by decide +kernel) j
    have r0 : 1*w-1=146+256*j := by omega
    rw [←r0] at a0
    have a1 := Row314AffineWordReplay.sound 8 440 768 47 81 (by decide +kernel) j
    have r1 : 3*w-1=440+768*j := by omega
    rw [←r1] at a1
    have a2 := Row314AffineWordReplay.sound 8 1322 2304 47 81 (by decide +kernel) j
    have r2 : 9*w-1=1322+2304*j := by omega
    rw [←r2] at a2
    simpa only [one_mul] using And.intro (a0.trans a1.symm) (a1.trans a2.symm)
  · let j:=w/256
    have place : w=185+256*j := by dsimp [j];omega
    have a0 := Row314AffineWordReplay.sound 8 184 256 20 27 (by decide +kernel) j
    have r0 : 1*w-1=184+256*j := by omega
    rw [←r0] at a0
    have a1 := Row314AffineWordReplay.sound 8 554 768 20 27 (by decide +kernel) j
    have r1 : 3*w-1=554+768*j := by omega
    rw [←r1] at a1
    have a2 := Row314AffineWordReplay.sound 8 1664 2304 20 27 (by decide +kernel) j
    have r2 : 9*w-1=1664+2304*j := by omega
    rw [←r2] at a2
    simpa only [one_mul] using And.intro (a0.trans a1.symm) (a1.trans a2.symm)

#print axioms remove
#print axioms odd_iff
#print axioms residues
#print axioms common_eight
end CollatzConjecture.HeightOneOddUnitWords

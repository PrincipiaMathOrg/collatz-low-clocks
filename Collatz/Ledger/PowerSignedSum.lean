import Collatz.Ledger.PowerSignedDrift

/-!
# Summability from a single signed progression

For a small spread at large gap use the single-branch saving.
The remaining two cases use the ordinary split and the bounded
relative merger already proved by PowerHart.
-/
namespace CollatzConjecture.PowerSignedHart
open PowerHart
open PowerPairTransfer (Inv)
open PowerBoundaryVariation (D)
open PowerBoundaryMeans (Small mass)
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 18000000

variable {P : ℕ → Prop} {s N B L : ℕ}

def Covers (s B L : ℕ) :=
  box (width s) ≤ (B:ℝ) ∧ s ≤ L ∧
    ∀ k : ℕ, k ≤ width s → ∀ c : ℤ, |c| ≤ (B:ℤ) → duration k c ≤ L

theorem cover (s : ℕ) : ∃ B L, Covers s B L := by
  obtain ⟨B,b⟩:=exists_nat_gt (box (width s))
  obtain ⟨L,t⟩:=uniform_duration (width s) B
  exact ⟨B,max s L,b.le,le_max_left _ _,fun k l c h => (t k l c h).trans (le_max_right _ _)⟩

theorem sorted (inv : Inv P) (rule : Step P s) (cap : Covers s B L)
    (x y : Arm) (h : x.i ≤ y.i) (l : L < N)
    (e : Earlier P (width s) (allowance (width s) L) N) :
    bill P x y N ≤ allowance (width s) L + price x y (width s) := by
  let q:=width s
  obtain ⟨b,p,t⟩:=cap
  have fallback (g : after x y q 0 0 ≤ price x y q-1) :
      bill P x y N ≤ allowance q L+price x y q := by
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
    have a:=e n (by omega) (x.child 0 0) (y.child 0 0)
    have m:=e n (by omega) (x.child 0 1) (y.child 0 1)
    unfold after at g
    unfold q at *
    linarith only [bill_succ x y inv (usual inv) (usual inv) n,a,m,g]
  by_cases a : x.i+width s+1 ≤ y.i
  · rcases le_total 100 (spread x y) with z|z
    · exact fallback (distant x y (by omega) z q)
    exact high x y inv rule a z (by omega) e
  rcases le_total (weight (width s)+100) (spread x y) with z|z
  · apply fallback
    unfold q
    linarith only [ordinary_cost x y h (width s),z,weight_pos (width s)]
  let k:=y.i-x.i
  have f : y.i=x.i+k := by omega
  have r : k ≤ width s := by omega
  have c : |offset x y k| ≤ (B:ℤ) := by
    exact_mod_cast (boxed x y k f r z).trans b
  have d:=t k r _ c
  have u:=saving inv x y (serves inv x y f) (d.trans l.le) e
  linarith only [u,adequate (width s) d]

theorem bound (inv : Inv P) (rule : Step P s) (cap : Covers s B L)
    (N : ℕ) (x y : Arm) : bill P x y N ≤ allowance (width s) L+price x y (width s) := by
  induction N using Nat.strong_induction_on generalizing x y with
  | ind N ih =>
    rcases le_or_gt N L with l|l
    · have a : (N:ℝ) ≤ L := by exact_mod_cast l
      linarith only [bill_le P x y N,price_nonneg x y (width s),allowance_bound (width s) L,a]
    rcases le_total x.i y.i with h|h
    · exact sorted inv rule cap x y h l ih
    rw [bill_symm P x y,price_swap x y]
    exact sorted inv rule cap y x h l ih

theorem fractions (inv : Inv P) (rule : Step P s) (x y : Arm) :
    Summable (frac P x y) := by
  obtain ⟨B,L,g⟩:=cover s
  apply summable_of_sum_range_le (c:=allowance (width s) L+price x y (width s))
  · intro n
    unfold frac
    positivity
  exact fun N => bound inv rule g N x y

theorem line_small (inv : Inv P) (rule : Step P s) : Small (D P) := by
  have g:=(fractions inv rule firstArm nextArm).comp_injective
    (show Function.Injective (fun n : ℕ => 2*n) by intro i j e;dsimp at e;omega)
  have e : mass (D P)=frac P firstArm nextArm ∘ (fun n : ℕ => 2*n) := by
    funext n
    simp only [mass,D,Function.comp_apply,frac,adjacent,pow_mul]
    norm_num
  change Summable (mass (D P))
  rw [e]
  exact g

#print axioms bound
#print axioms fractions
#print axioms line_small
end
end CollatzConjecture.PowerSignedHart

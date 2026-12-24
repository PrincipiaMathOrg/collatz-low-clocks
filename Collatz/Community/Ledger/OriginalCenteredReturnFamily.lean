import Collatz.Community.Ledger.OriginalTransientShortPath
import Collatz.Community.Ledger.OriginalUpperWindowDensity

/-! # Centered physical return families

A single intercept at each scale realizes the entire physical block.
The center controls its short upper arrivals, while the wide-stride
estimate controls the remaining clocks. Every physical conclusion
implied by this upper exclusion holds with limiting share one.
-/
namespace CollatzConjecture.OriginalCenteredReturnFamily

open Filter
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open WidePaidDiophantine (CZRational23)
open OriginalTwelveJointResidual (NoUpper)
open OriginalTransientShortPath (Transient SeedFree)
open OriginalUpperWindowDensity (Success)
set_option Elab.async false

/-- One complete consecutive block of physical parents with the given
intercept address and the stated original bit horizon. -/
def Block (a : ℕ) (W : ℕ→Prop) (m : ℕ) : Prop :=
  ∃ A, 2^(1000*m) ≤ A ∧ A ≡ a [MOD 3^(10*m-1)] ∧
    ∀ t<count m, let P:=A+stride m*t
      P.log2+1 ≤ 1251*m ∧ W P

/-- The chosen intercept depends only on the center, physical family and
scale. The arbitrary initial value makes the sequence total. -/
noncomputable def origin (a : ℕ) (W : ℕ→Prop) (m : ℕ) : ℕ := by
  classical
  exact if h : Block a W m then Classical.choose h else 0

noncomputable def parent (a : ℕ) (W : ℕ→Prop) (m t : ℕ) : ℕ :=
  origin a W m+stride m*t

noncomputable def members (a : ℕ) (W G : ℕ→Prop) (m : ℕ) : Finset ℕ :=
  OriginalUpperWindowDensity.sites (fun n t=>G (parent a W n t)) m

theorem mem_members {a m t : ℕ} {W G : ℕ→Prop} :
    t∈members a W G m ↔ t<count m ∧ G (parent a W m t) :=
  OriginalUpperWindowDensity.mem_sites (G:=fun n u=>G (parent a W n u))

theorem origin_spec {a m : ℕ} {W : ℕ→Prop} (h : Block a W m) :
    2^(1000*m) ≤ origin a W m ∧ origin a W m ≡ a [MOD 3^(10*m-1)] ∧
    ∀ t<count m, (parent a W m t).log2+1 ≤ 1251*m ∧ W (parent a W m t) := by
  classical
  simpa only [parent,origin,dite_eq_left h] using Classical.choose_spec h

variable {a : ℕ} {W G : ℕ→Prop}

private theorem estimates (ap : 0<a) (trans : Transient (9*a-1)) (free : SeedFree (9*a-1))
    (blocks : ∀ᶠ m in atTop, Block a W m) :
    (∀ᶠ m in atTop, 2^(1000*m) ≤ origin a W m) ∧
    ∀ K : ℕ, ∀ᶠ m in atTop, K*(OriginalRowZeroTwelveShortPath.accepts m (origin a W m)).card ≤ count m := by
  refine ⟨blocks.mono (fun _ h=>(origin_spec h).1),?_⟩
  intro K
  let c:=9*a-1
  have cp : 0<c := by dsimp only [c];omega
  have fee : 2*c ≤ c*(8*196609) := (Nat.mul_comm 2 c).le.trans
    (Nat.mul_le_mul_left c (by decide : 2 ≤ 8*196609))
  filter_upwards [blocks,OriginalTransientShortPath.scaled a c K ap cp fee trans free] with m h bound
  exact bound (origin a W m) (origin_spec h).1 (origin_spec h).2.1

private theorem transfer (blocks : ∀ᶠ m in atTop, Block a W m)
    (rule : ∀ᶠ m in atTop, ∀ P : ℕ, P.log2+1 ≤ 1251*m → W P → NoUpper P (2000*m) → G P) :
    ∀ᶠ m in atTop, ∀ t<count m, Success (origin a W) m t →
      W (parent a W m t) ∧ G (parent a W m t) := by
  filter_upwards [blocks,rule] with m h applyRule
  intro t ht noUpper
  obtain ⟨cap,physical⟩ := (origin_spec h).2.2 t ht
  exact ⟨physical,applyRule _ cap physical noUpper⟩

/-- The relative share uses every index of the complete chosen block
and the same intercept for every accuracy requirement. -/
theorem share (cz : CZRational23) (ap : 0<a) (trans : Transient (9*a-1)) (free : SeedFree (9*a-1))
    (blocks : ∀ᶠ m in atTop, Block a W m)
    (rule : ∀ᶠ m in atTop, ∀ P : ℕ, P.log2+1 ≤ 1251*m → W P → NoUpper P (2000*m) → G P) :
    Tendsto (fun m=>((members a W G m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) := by
  obtain ⟨large,short⟩:=estimates ap trans free blocks
  exact OriginalUpperWindowDensity.share cz (origin a W) large short (fun m t=>G (parent a W m t))
    ((transfer blocks rule).mono fun _ h t ht noUpper=>(h t ht noUpper).2)

/-- Counting distinct physical values in both numerator and denominator
gives the same limit on the chosen blocks. -/
theorem physical_share (cz : CZRational23) (ap : 0<a) (trans : Transient (9*a-1))
    (free : SeedFree (9*a-1)) (blocks : ∀ᶠ m in atTop, Block a W m)
    (rule : ∀ᶠ m in atTop, ∀ P : ℕ, P.log2+1 ≤ 1251*m → W P → NoUpper P (2000*m) → G P) :
    Tendsto (fun m=>
      (((members a W G m).image (parent a W m)).card:ℝ)/
      (((Finset.range (count m)).image (parent a W m)).card:ℝ)) atTop (nhds 1) := by
  obtain ⟨large,short⟩:=estimates ap trans free blocks
  exact OriginalUpperWindowDensity.physical_share cz (origin a W) large short (fun m t=>G (parent a W m t))
    ((transfer blocks rule).mono fun _ h t ht noUpper=>(h t ht noUpper).2)

/-- Arbitrarily large physical parents retain their actual block index
and the full two-thousand-m upper exclusion. -/
theorem witness (cz : CZRational23) (ap : 0<a) (trans : Transient (9*a-1)) (free : SeedFree (9*a-1))
    (blocks : ∀ᶠ m in atTop, Block a W m)
    (rule : ∀ᶠ m in atTop, ∀ P : ℕ, P.log2+1 ≤ 1251*m → W P → NoUpper P (2000*m) → G P)
    (L : ℕ) : ∃ m>L, ∃ t<count m, let P:=parent a W m t
      L<P ∧ W P ∧ NoUpper P (2000*m) ∧ G P := by
  obtain ⟨large,short⟩:=estimates ap trans free blocks
  obtain ⟨m,ml,t,ht,pl,noUpper,wp,gp⟩:=OriginalUpperWindowDensity.cofinal cz (origin a W) large short
    (fun m t=>W (parent a W m t) ∧ G (parent a W m t)) (transfer blocks rule) L
  exact ⟨m,ml,t,ht,pl,wp,noUpper,gp⟩

theorem cofinal (cz : CZRational23) (ap : 0<a) (trans : Transient (9*a-1)) (free : SeedFree (9*a-1))
    (blocks : ∀ᶠ m in atTop, Block a W m)
    (rule : ∀ᶠ m in atTop, ∀ P : ℕ, P.log2+1 ≤ 1251*m → W P → NoUpper P (2000*m) → G P)
    (L : ℕ) : ∃ P>L, G P := by
  obtain ⟨m,_,t,_,pl,_,_,gp⟩:=witness cz ap trans free blocks rule L
  exact ⟨parent a W m t,pl,gp⟩

#print axioms share
#print axioms physical_share
#print axioms witness
#print axioms cofinal
end CollatzConjecture.OriginalCenteredReturnFamily

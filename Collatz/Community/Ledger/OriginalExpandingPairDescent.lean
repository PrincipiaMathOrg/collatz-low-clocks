import Collatz.Community.Ledger.OriginalSeparatedCycleBlocks
import Collatz.Community.Ledger.OriginalTwoDonorInterval

/-! # A common stopping rule for expanding original-pair reductions

Every step transports the two ordinary components and increases the
physical parent relative to its child by at least a fixed factor.
Once their cumulative ratio pays for the terminal and its row-zero
source, the original induction can evaluate both components separately.
The argument allows either orientation at each step. For the signed
cycle constructions a dyadic divisibility also bounds the total lap
clock in terms of the outer label's own binary observation length.
-/
namespace CollatzConjecture.OriginalExpandingPairDescent

open Function
open OriginalSinglePairReduction (upper Coupled Invariant Q)
open OriginalTwoDonorInterval (Affordable)
open OriginalSeparatedCycleBlocks (Parameters Certified Run)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000

abbrev fee : ℕ := 196609

/-- At any positive physical terminal, two concrete starts suffice in
either orientation as soon as the row-zero source has the original price. -/
theorem of_small_terminal {P Z : ℕ} (positive : 0<Z) (link : Coupled P Z)
    (paid : fee*(4*Z-1) ≤ P) : Affordable P P ∧ Affordable P (upper P) :=
  OriginalTwoDonorInterval.transport_pair link
    ⟨Z,positive,by dsimp only [fee] at paid ⊢;omega,0,0,rfl⟩
    ⟨4*Z-1,by omega,paid,2,0,OriginalRowZeroInheritedCallback.source_upper Z⟩

/-- A different parity word or a reversal of the two components may
occur at each edge. Only the lower bound on its physical ratio is shared. -/
inductive Path (a g : ℕ) : ℕ→ℕ→ℕ→Prop where
  | zero {Z} (positive : 0<Z) : Path a g 0 Z Z
  | succ {k P C Z} (scale : g*C≤a*P) (link : Coupled P C) (rest : Path a g k C Z) :
      Path a g (k+1) P Z

theorem Path.scale {a g k P Z : ℕ} (path : Path a g k P Z) : g^k*Z ≤ a^k*P := by
  induction path with
  | zero => simp
  | @succ k P C Z rate link tail ih =>
    calc
      _ = g*(g^k*Z) := by rw [pow_succ];ring
      _ ≤ g*(a^k*C) := Nat.mul_le_mul_left _ ih
      _ = a^k*(g*C) := by ring
      _ ≤ a^k*(a*P) := Nat.mul_le_mul_left _ rate
      _ = _ := by rw [pow_succ];ring

theorem Path.link {a g k P Z : ℕ} (path : Path a g k P Z) : Coupled P Z := by
  induction path with
  | zero => exact .inl ⟨⟨0,0,rfl⟩,⟨0,0,rfl⟩⟩
  | succ _ same _ ih => exact same.trans ih

theorem Path.positive {a g k P Z : ℕ} (path : Path a g k P Z) : 0<Z := by
  induction path <;> assumption

theorem monotone_rate {a g r t k : ℕ} (gain : a≤g) (threshold : t*a^r≤g^r) (depth : r≤k) :
    t*a^k≤g^k := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le depth
  simpa only [pow_add,Nat.mul_assoc] using Nat.mul_le_mul threshold (Nat.pow_le_pow_left gain s)

/-- A fixed finite number of steps suffices for every strictly expanding
lower ratio, independently of the positive starts and the edge words. -/
theorem threshold {a g : ℕ} (pos : 0<a) (gain : a<g) (t : ℕ) :
    ∃ r : ℕ, ∀ k≥r, t*a^k≤g^k := by
  have ap : (0:ℚ)<a := by exact_mod_cast pos
  have rat : 1<(g:ℚ)/a := (one_lt_div ap).mpr (by exact_mod_cast gain)
  obtain ⟨r,large⟩:=pow_unbounded_of_one_lt (t:ℚ) rat
  rw [div_pow,lt_div_iff₀ (pow_pos ap r)] at large
  have raw : t*a^r≤g^r := by exact_mod_cast large.le
  exact ⟨r,fun _ d=>monotone_rate gain.le raw d⟩

theorem Path.price {a g k P Z t : ℕ} (path : Path a g k P Z) (pos : 0<a)
    (ratio : t*a^k ≤ g^k) : t*Z ≤ P :=
  Nat.le_of_mul_le_mul_left (c:=a^k) (calc
    a^k*(t*Z) = (t*a^k)*Z := by ring
    _ ≤ g^k*Z := Nat.mul_le_mul_right Z ratio
    _ ≤ a^k*P := path.scale) (by positivity)

theorem Path.paid {a g k P Z : ℕ} (path : Path a g k P Z) (pos : 0<a)
    (ratio : (4*fee)*a^k ≤ g^k) : Affordable P P ∧ Affordable P (upper P) := by
  have size:=path.price pos ratio
  exact of_small_terminal path.positive path.link (by dsimp only [fee] at size ⊢;omega)

theorem Path.callback {a g k P Z : ℕ} (path : Path a g k P Z) (pos : 0<a)
    (ratio : (4*fee)*a^k≤g^k) (sparse : S P) {I : ℕ→Prop}
    (inv : Invariant I) (below : TriplingAgreementBelowWith V I P) :
    (I P ↔ I 1) ∧ (I (upper P) ↔ I 1) ∧ Q I P := by
  obtain ⟨lo,hi⟩:=path.paid pos ratio
  have left:=lo.label sparse inv below
  have right:=hi.label sparse inv below
  exact ⟨left,right,left.trans right.symm⟩

theorem of_run {f : Parameters} {lo up a g H k P Z : ℕ} (cert : Certified f lo up)
    (rate : g*2^f.period ≤ a*3^f.odds) (way : Run f H k P Z) : Path a g k P Z := by
  induction way with
  | zero node => exact .zero ((by decide : 0<154).trans_le node.large)
  | @succ k P C Z node edge tail ih =>
    have edgeGain : 3^f.odds*C ≤ 2^f.period*P := (Nat.le_add_right _ f.intercept).trans_eq edge
    have rate' : g*C ≤ a*P := Nat.le_of_mul_le_mul_left (c:=2^f.period) (calc
      2^f.period*(g*C) = (g*2^f.period)*C := by ring
      _ ≤ (a*3^f.odds)*C := Nat.mul_le_mul_right _ rate
      _ = a*(3^f.odds*C) := by ring
      _ ≤ a*(2^f.period*P) := Nat.mul_le_mul_left _ edgeGain
      _ = _ := by ring) (by positivity)
    exact .succ rate' (.inl ⟨⟨lo,_,(cert.lower edge node.near).symm⟩,
      ⟨up,_,(cert.upper_return edge node.near).symm⟩⟩) ih

theorem split {f : Parameters} {a b H P Z : ℕ} (way : Run f H (a+b) P Z) :
    ∃ C, Run f H a P C ∧ Run f H b C Z := by
  induction a generalizing P with
  | zero => exact ⟨P,.zero way.first,by simpa using way⟩
  | succ a ih =>
    rw [Nat.succ_add] at way
    cases way with
    | succ node edge tail =>
      obtain ⟨C,front,back⟩:=ih tail
      exact ⟨C,.succ node edge front,back⟩

private theorem centered {f : Parameters} {lo up C P : ℕ} (cert : Certified f lo up)
    (edge : f.Edge P C) : 3^f.odds*f.mass C=2^f.period*f.mass P := by
  have gain : f.den+2^f.period=3^f.odds := Nat.sub_add_cancel cert.expands.le
  have move:=congrArg (f.den*·) (show 3^f.odds*C+f.intercept=2^f.period*P from edge)
  unfold Parameters.mass
  linear_combination move + f.intercept*gain.symm

private theorem deeper {f : Parameters} {lo up C P w : ℕ} (cert : Certified f lo up)
    (edge : f.Edge P C) (near : f.Near w P) : f.Near (f.period+w) C := by
  obtain ⟨t,h⟩:=near
  apply ((by decide : Nat.Coprime 2 3).pow (f.period+w) f.odds).dvd_of_dvd_mul_left
  refine ⟨t,?_⟩
  rw [centered cert edge,h,pow_add,Nat.mul_assoc]

theorem run_address {f : Parameters} {lo up H k P Z w : ℕ} (cert : Certified f lo up)
    (way : Run f H k P Z) (near : f.Near w P) : f.Near (f.period*k+w) Z := by
  induction way generalizing w with
  | zero => simpa using near
  | succ _ edge _ ih =>
    simpa only [Nat.mul_succ,Nat.add_assoc] using ih (deeper cert edge near)

/-- The total lap clock plus the outer dyadic precision costs at most
one period beyond the outer label's binary length. -/
theorem clock_budget {f : Parameters} {lo up H k P Z : ℕ} (cert : Certified f lo up)
    (way : Run f H k P Z) :
    f.period*k+max H ((P.log2+1)/3)+f.loss ≤ f.period+(P.log2+1) := by
  have scale : f.den ≤ 2^f.period := by
    have hg:=cert.ceiling
    unfold Parameters.den
    omega
  have pos : 0<f.den := Nat.sub_pos_of_lt cert.expands
  have zp := (by decide : 0<154).trans_le way.last.large
  have price:=cert.intercept_bound.trans (Nat.mul_le_mul_right (2^f.period) way.last.large)
  have upBound : f.mass Z ≤ 2^(f.period+1)*P := calc
    _ ≤ 2^f.period*Z+2^f.period*Z := Nat.add_le_add (Nat.mul_le_mul_right _ scale)
      (by simpa only [Nat.mul_comm Z _] using price)
    _ = 2^(f.period+1)*Z := by rw [pow_succ];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (way.ordered cert)
  have positive : 0<f.mass Z := Nat.add_pos_left (Nat.mul_pos pos zp) _
  have actual:=Nat.le_of_dvd positive (run_address cert way way.first.address)
  have next : P<2^(P.log2+1) :=
    (Nat.log2_lt (by have :=way.first.large;omega : P≠0)).mp (Nat.lt_succ_self _)
  have bound:=(actual.trans upBound).trans_lt (Nat.mul_lt_mul_of_pos_left next (by positivity))
  rw [←pow_add] at bound
  have bits:=(Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp bound
  omega

/-- After four laps the full cumulative clock plus the certificate's
precision margin fits the actual outer binary horizon. -/
theorem inside {f : Parameters} {lo up H k P Z : ℕ} (cert : Certified f lo up)
    (way : Run f H k P Z) (deep : 4≤k) : f.period*k+f.loss ≤ P.log2+1 := by
  have bound:=clock_budget cert way
  have four:=Nat.mul_le_mul_left f.period deep
  omega

#print axioms of_small_terminal
#print axioms threshold
#print axioms Path.callback
#print axioms clock_budget
#print axioms inside
end CollatzConjecture.OriginalExpandingPairDescent

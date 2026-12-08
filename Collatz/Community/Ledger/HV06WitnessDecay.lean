import Collatz.Community.Ledger.HV06GlobalWitness

/-!
# Uniform physical decay of the actual HV06 unequal-witness union

This verifies the explicit profile calculation in findings n-67f94827fe.
It bounds the ENTIRE actual witness class before choosing a retained run.
No capacity limit, small-mass union, or Subspace input is assumed here.
-/

set_option maxHeartbeats 2000000

namespace CollatzConjecture.HV06WitnessDecay

open HV06GlobalWitness HV06PhysicalWitness Finset Filter
open scoped Topology

def quadraticCost (c d q : ℕ) : ℕ := 5*c*d+2*q
def linearCost (c d : ℕ) : ℕ := 17*d+9*c
def profileThreshold (c d q : ℕ) : ℕ := quadraticCost c d q+linearCost c d+22

theorem succ_le_two_pow {a p : ℕ} (h : a≤2^p) : a+1≤2^(p+1) := by
  have hp : 1≤2^p := Nat.one_le_two_pow
  rw [pow_succ]
  omega

theorem real_succ_le_two_pow {a p : ℕ} (h : a≤2^p) :
    ((a+1:ℕ):ℝ)≤(2:ℝ)^(p+1) := by
  exact_mod_cast succ_le_two_pow h

theorem family_profile (c d n K T G : ℕ) (hK : K≤c*n)
    (hT : T≤2^(d*n)) (hG : G≤2^(d*n)) :
    familyBound K T G≤2^(4*c*d*n^2+(10*d+7*c)*n+13) := by
  have hK1 : K+1≤2^(K+1) := (K+1).lt_two_pow_self.le
  have hT1 := succ_le_two_pow hT
  have hG1 := succ_le_two_pow hG
  calc
    _ ≤ (2^(K+1))^3*(2^(d*n+1))^(2*K+10)*(2^(d*n+1))^(2*K) := by
      dsimp [familyBound]
      gcongr
    _ = 2^(3*(K+1)+(d*n+1)*(4*K+10)) := by
      simp only [← pow_mul,← pow_add]
      congr 1
      ring
    _ ≤ 2^(3*(c*n+1)+(d*n+1)*(4*c*n+10)) := by
      apply Nat.pow_le_pow_right (by decide)
      simpa only [Nat.mul_assoc] using Nat.add_le_add
        (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hK 1))
        (Nat.mul_le_mul_left (d*n+1) (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hK) 10))
    _ = _ := by congr 1; ring

theorem two_rpow_negative_nat (k h : ℕ) :
    (2:ℝ)^(-(k:ℝ)*(h:ℝ))=1/(2:ℝ)^(k*h) := by
  rw [show -(k:ℝ)*(h:ℝ)=-((k*h:ℕ):ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div]

theorem dyadic_saving_natural (T h : ℕ) (D R : ℝ) :
    dyadicSaving T (h:ℝ) D R=(2:ℝ)^(2*D)*
      (1/(2:ℝ)^(2*h)+6*R*((T+1:ℕ):ℝ)/(2:ℝ)^(70*h)) := by
  unfold dyadicSaving
  have h2 : (2:ℝ)^(-2*(h:ℝ))=1/(2:ℝ)^(2*h) := by
    simpa only [Nat.cast_ofNat] using two_rpow_negative_nat 2 h
  have h70 : (2:ℝ)^(-70*(h:ℝ))=1/(2:ℝ)^(70*h) := by
    simpa only [Nat.cast_ofNat] using two_rpow_negative_nat 70 h
  rw [h2,h70]
  ring

/-- A finite decay estimate from the actual flank bands, with the
arithmetic loss bounded explicitly rather than hidden in O-notation. -/
theorem saving_profile (d n h T : ℕ) (D R : ℝ)
    (hT : T≤2^(d*n)) (hR0 : 0≤R) (hR : R≤(2:ℝ)^(d*n))
    (hD : D≤((d*n:ℕ):ℝ)) (hgap : 2*d*n+4≤68*h) :
    dyadicSaving T (h:ℝ) D R≤(2:ℝ)^(2*d*n+1)/(2:ℝ)^(2*h) := by
  have hT1 := real_succ_le_two_pow hT
  have hDpow : (2:ℝ)^(2*D)≤(2:ℝ)^(2*d*n) := by
    rw [← Real.rpow_natCast (2:ℝ) (2*d*n)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast at hD ⊢
    nlinarith
  have hcoef : 6*R*((T+1:ℕ):ℝ)≤(2:ℝ)^(2*d*n+4) := by
    calc
      _ ≤ 8*(2:ℝ)^(d*n)*(2:ℝ)^(d*n+1) := by gcongr; norm_num
      _ = _ := by
        rw [show 2*d*n+4=d*n+(d*n+1)+3 by ring,pow_add,pow_add]
        norm_num
        ring
  have hsecond : 6*R*((T+1:ℕ):ℝ)/(2:ℝ)^(70*h)≤1/(2:ℝ)^(2*h) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ (2:ℝ)^(2*d*n+4)*(2:ℝ)^(2*h) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (2:ℝ)^(2*d*n+4+2*h) := (pow_add (2:ℝ) (2*d*n+4) (2*h)).symm
      _ ≤ (2:ℝ)^(70*h) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by ring
  rw [dyadic_saving_natural]
  have hinner : 1/(2:ℝ)^(2*h)+6*R*((T+1:ℕ):ℝ)/(2:ℝ)^(70*h)≤2/(2:ℝ)^(2*h) := by
    calc
      _ ≤ 1/(2:ℝ)^(2*h)+1/(2:ℝ)^(2*h) := add_le_add le_rfl hsecond
      _ = _ := by ring
  calc
    _ ≤ (2:ℝ)^(2*d*n)*(2/(2:ℝ)^(2*h)) := by
      exact mul_le_mul hDpow hinner (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- The polynomial threshold suffices both for the bridge saving and
for the final geometric bound. -/
theorem threshold_properties (c d q n h : ℕ) (hn : profileThreshold c d q≤n)
    (hh : n^3≤h) :
    1≤n ∧ 2*d*n+4≤68*h ∧
      quadraticCost c d q*n^2+linearCost c d*n+21+n≤h := by
  have hn0 := hn
  dsimp [profileThreshold,quadraticCost,linearCost] at hn0
  have hn1 : 1≤n := by omega
  have hdn : d≤n := by omega
  have hn2 : n≤n^2 := by nlinarith
  have hd2 : d≤n^2 := hdn.trans hn2
  have hn3 : 1≤n^3 := by nlinarith
  have hbridge : 2*d*n+4≤68*h := by
    have hm := Nat.mul_le_mul_right (2*n) hd2
    nlinarith
  refine ⟨hn1,hbridge,?_⟩
  have hb := Nat.mul_le_mul_left (linearCost c d) hn2
  have h1 : 1≤n^2 := hn1.trans hn2
  have hc := Nat.mul_le_mul_left 21 h1
  calc
    _ ≤ quadraticCost c d q*n^2+linearCost c d*n^2+21*n^2+n^2 := by omega
    _ = profileThreshold c d q*n^2 := by dsimp [profileThreshold]; ring
    _ ≤ n*n^2 := Nat.mul_le_mul_right (n^2) hn
    _ = n^3 := by ring
    _ ≤ _ := hh

/-- Concrete finite budgets only. In particular this record contains no
small-mass, typicality, witness-cover or asymptotic conclusion. -/
structure Profile (c d q n : ℕ) where
  height : ℕ
  edits : ℕ
  horizon : ℕ
  gaps : ℕ
  lifts : ℕ
  terminal : ℕ
  radius : ℝ
  scaleFloor : ℝ
  bandError : ℝ
  height_lower : n^3≤height
  edits_le : edits≤c*n
  horizon_le : horizon≤2^(d*n)
  gaps_le : gaps≤2^(d*n)
  lifts_le : lifts≤2^(d*n)
  radius_one : 1≤radius
  radius_le : radius≤(2:ℝ)^(d*n)
  error_nonneg : 0≤bandError
  error_le : bandError≤((d*n:ℕ):ℝ)
  terminal_le : terminal≤2^(height+q*n^2)
  scale_floor : (2:ℝ)^height ≤ scaleFloor

theorem Profile.scaleFloor_pos {c d q n : ℕ} (p : Profile c d q n) : 0<p.scaleFloor :=
  (by positivity : (0:ℝ)<2^p.height).trans_le p.scale_floor

def profileLoss (c d q n : ℕ) : ℕ :=
  quadraticCost c d q*n^2+linearCost c d*n+21

theorem Profile.finite_rhs_bound {c d q n : ℕ} (p : Profile c d q n)
    (hn : profileThreshold c d q≤n) :
    ((p.lifts+1:ℕ):ℝ)^2*((p.terminal+1:ℕ):ℝ)^2*
      (familyBound p.edits p.horizon p.gaps:ℝ)*(2*p.radius)^(p.edits+3)*2^p.edits*
      dyadicSaving p.horizon (p.height:ℝ) p.bandError p.radius/p.scaleFloor ≤
      (2:ℝ)^(profileLoss c d q n)/(2:ℝ)^p.height := by
  have hR0 : 0≤p.radius := by linarith [p.radius_one]
  obtain ⟨_,hbridge,_⟩ := threshold_properties c d q n p.height hn p.height_lower
  have hsave := saving_profile d n p.height p.horizon p.bandError p.radius
    p.horizon_le hR0 p.radius_le p.error_le hbridge
  have hsave0 : 0≤dyadicSaving p.horizon (p.height:ℝ) p.bandError p.radius := by
    unfold dyadicSaving
    positivity
  have hE1 := real_succ_le_two_pow p.lifts_le
  have hM1 := real_succ_le_two_pow p.terminal_le
  have hE : ((p.lifts+1:ℕ):ℝ)^2≤(2:ℝ)^(2*(d*n+1)) := by
    calc
      _ ≤ ((2:ℝ)^(d*n+1))^2 := by gcongr
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have hM : ((p.terminal+1:ℕ):ℝ)^2≤(2:ℝ)^(2*(p.height+q*n^2+1)) := by
    calc
      _ ≤ ((2:ℝ)^(p.height+q*n^2+1))^2 := by gcongr
      _ = _ := by rw [← pow_mul]; congr 1; ring
  let f := 4*c*d*n^2+(10*d+7*c)*n+13
  have hF : (familyBound p.edits p.horizon p.gaps:ℝ)≤(2:ℝ)^f := by
    exact_mod_cast family_profile c d n p.edits p.horizon p.gaps p.edits_le p.horizon_le p.gaps_le
  let r := (d*n+1)*(c*n+3)
  have hrad : (2*p.radius)^(p.edits+3)≤(2:ℝ)^r := by
    calc
      _ ≤ ((2:ℝ)^(d*n+1))^(p.edits+3) := by
        gcongr
        rw [pow_succ]
        nlinarith [p.radius_le]
      _ ≤ ((2:ℝ)^(d*n+1))^(c*n+3) := by
        apply pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
        exact Nat.add_le_add_right p.edits_le 3
      _ = _ := by rw [← pow_mul]
  have hK : (2:ℝ)^p.edits≤(2:ℝ)^(c*n) := pow_le_pow_right₀ (by norm_num) p.edits_le
  have he : 2*(d*n+1)+2*(p.height+q*n^2+1)+f+r+c*n+(2*d*n+1) =
      2*p.height+profileLoss c d q n := by
    dsimp [f,r,profileLoss,quadraticCost,linearCost]
    ring
  have hprod : (2:ℝ)^(2*(d*n+1))*(2:ℝ)^(2*(p.height+q*n^2+1))*(2:ℝ)^f*
      (2:ℝ)^r*(2:ℝ)^(c*n)*(2:ℝ)^(2*d*n+1)=
      (2:ℝ)^(2*p.height+profileLoss c d q n) := by
    simp only [← pow_add]
    rw [he]
  calc
    _ ≤ (2:ℝ)^(2*(d*n+1))*(2:ℝ)^(2*(p.height+q*n^2+1))*(2:ℝ)^f*
        (2:ℝ)^r*(2:ℝ)^(c*n)*((2:ℝ)^(2*d*n+1)/(2:ℝ)^(2*p.height))/(2:ℝ)^p.height := by
      gcongr
      exact p.scale_floor
    _ = _ := by
      calc
        _ = ((2:ℝ)^(2*(d*n+1))*(2:ℝ)^(2*(p.height+q*n^2+1))*(2:ℝ)^f*
            (2:ℝ)^r*(2:ℝ)^(c*n)*(2:ℝ)^(2*d*n+1)/(2:ℝ)^(2*p.height))/(2:ℝ)^p.height := by ring
        _ = ((2:ℝ)^(2*p.height+profileLoss c d q n)/(2:ℝ)^(2*p.height))/(2:ℝ)^p.height := by rw [hprod]
        _ = _ := by rw [pow_add]; field_simp

theorem Profile.geometric_rhs_bound {c d q n : ℕ} (p : Profile c d q n)
    (hn : profileThreshold c d q≤n) :
    (2:ℝ)^(profileLoss c d q n)/(2:ℝ)^p.height≤(1/2:ℝ)^n := by
  obtain ⟨_,_,he⟩ := threshold_properties c d q n p.height hn p.height_lower
  rw [one_div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (2:ℝ)^(profileLoss c d q n+n) := by rw [pow_add]
    _ ≤ (2:ℝ)^p.height := pow_le_pow_right₀ (by norm_num) he
    _ = _ := by ring

/-- Uniform in all original pairings and all per-source choices of scripts,
cut positions, dyadic lifts, terminal states and qualifying witnesses. -/
theorem Profile.mass_le_geometric {c d q n : ℕ} (p : Profile c d q n)
    (hn : profileThreshold c d q≤n) (N : ℕ) (hN : 0<N)
    (P : Finset (ℕ×ℕ)) (π : (ℕ×ℕ)→ℝ) (hπ : ∀ e∈P,0≤π e)
    (hrow : ∀ x, ∑ e∈P.filter (fun e=>e.1=x),π e ≤ 1/(N:ℝ))
    (hP : ∀ v∈P, ∃ core o : ℕ×ℕ, o.1≤p.terminal ∧ o.2≤p.terminal ∧
      (CountingStep.dyadic p.lifts).accepts v core ∧
      Nonempty (BandWitness p.edits p.horizon p.gaps p.radius N p.scaleFloor
        p.height p.bandError core o)) :
    ∑ e∈P,π e≤(1/2:ℝ)^n := by
  have h := global_band_capacity p.edits p.horizon p.gaps p.lifts p.terminal N
    p.radius p.scaleFloor p.height p.bandError p.radius_one p.scaleFloor_pos p.error_nonneg hN
    P π hπ hrow hP
  exact h.trans ((p.finite_rhs_bound hn).trans (p.geometric_rhs_bound hn))

/-- Physical labels and BOTH marginal caps use the original population.
Weights outside [1,N]² have no role. -/
structure Coupling (N : ℕ) where
  weight : ℕ → ℕ → ℝ
  nonneg : ∀ x∈Icc 1 N, ∀ y∈Icc 1 N, 0≤weight x y
  row : ∀ x∈Icc 1 N, (∑ y∈Icc 1 N,weight x y)≤1/(N:ℝ)
  column : ∀ y∈Icc 1 N, (∑ x∈Icc 1 N,weight x y)≤1/(N:ℝ)

def grid (N : ℕ) : Finset (ℕ×ℕ) := (Icc 1 N).product (Icc 1 N)

noncomputable def Coupling.mass {N : ℕ} (ρ : Coupling N) : ℝ :=
  ∑ x∈Icc 1 N, ∑ y∈Icc 1 N,ρ.weight x y

noncomputable def Coupling.support {N : ℕ} (ρ : Coupling N) : Finset (ℕ×ℕ) := by
  classical
  exact (grid N).filter (fun e=>0<ρ.weight e.1 e.2)

def Coupling.zero (N : ℕ) : Coupling N where
  weight := fun _ _=>0
  nonneg := by intros; norm_num
  row := by intros; simp
  column := by intros; simp

theorem Coupling.mass_nonneg {N : ℕ} (ρ : Coupling N) : 0≤ρ.mass := by
  apply Finset.sum_nonneg
  intro x hx
  exact Finset.sum_nonneg (fun y hy=>ρ.nonneg x hx y hy)

theorem Coupling.support_subset {N : ℕ} (ρ : Coupling N) : ρ.support⊆grid N := by
  classical
  exact Finset.filter_subset _ _

theorem Coupling.mass_eq_support {N : ℕ} (ρ : Coupling N) :
    ρ.mass=∑ e∈ρ.support,ρ.weight e.1 e.2 := by
  classical
  have hs : (∑ e∈ρ.support,ρ.weight e.1 e.2)=∑ e∈grid N,ρ.weight e.1 e.2 := by
    apply Finset.sum_subset ρ.support_subset
    intro e he hnot
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp he
    have hle : ρ.weight e.1 e.2≤0 := by
      have hh : ¬0<ρ.weight e.1 e.2 := by
        intro hp
        exact hnot (Finset.mem_filter.mpr ⟨he,hp⟩)
      linarith
    exact le_antisymm hle (ρ.nonneg _ hx _ hy)
  rw [hs]
  exact (Finset.sum_product (Icc 1 N) (Icc 1 N) (fun e : ℕ×ℕ=>ρ.weight e.1 e.2)).symm

theorem Coupling.support_row {N : ℕ} (ρ : Coupling N) (x : ℕ) :
    ∑ e∈ρ.support.filter (fun e=>e.1=x),ρ.weight e.1 e.2≤1/(N:ℝ) := by
  classical
  by_cases hx : x∈Icc 1 N
  · have hsub : ρ.support.filter (fun e=>e.1=x)⊆(grid N).filter (fun e=>e.1=x) := by
      intro e he
      exact Finset.mem_filter.mpr ⟨ρ.support_subset (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
    have hsum : (∑ e∈ρ.support.filter (fun e=>e.1=x),ρ.weight e.1 e.2)≤
        ∑ e∈(grid N).filter (fun e=>e.1=x),ρ.weight e.1 e.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro e he _
      obtain ⟨hgrid,_⟩ := Finset.mem_filter.mp he
      obtain ⟨he1,he2⟩ := Finset.mem_product.mp hgrid
      exact ρ.nonneg _ he1 _ he2
    have hset : (grid N).filter (fun e=>e.1=x)=({x}:Finset ℕ).product (Icc 1 N) := by
      ext e
      constructor
      · intro he
        obtain ⟨hgrid,hex⟩ := Finset.mem_filter.mp he
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hex,(Finset.mem_product.mp hgrid).2⟩
      · intro he
        obtain ⟨hex,hy⟩ := Finset.mem_product.mp he
        have hex' : e.1=x := Finset.mem_singleton.mp hex
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simpa only [hex'] using hx,hy⟩,hex'⟩
    apply hsum.trans
    rw [hset]
    calc
      _ = ∑ a∈({x}:Finset ℕ),∑ y∈Icc 1 N,ρ.weight a y :=
        Finset.sum_product _ _ (fun e : ℕ×ℕ=>ρ.weight e.1 e.2)
      _ ≤ _ := by simpa only [Finset.sum_singleton] using ρ.row x hx
  · have hzero : ρ.support.filter (fun e=>e.1=x)=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      obtain ⟨hsupp,hex⟩ := Finset.mem_filter.mp he
      have he1 := (Finset.mem_product.mp (ρ.support_subset hsupp)).1
      exact hx (by simpa only [hex] using he1)
    rw [hzero,Finset.sum_empty]
    positivity

def WitnessSupported {c d q n N : ℕ} (p : Profile c d q n) (ρ : Coupling N) : Prop :=
  ∀ x∈Icc 1 N, ∀ y∈Icc 1 N, 0<ρ.weight x y →
    ∃ core o : ℕ×ℕ, o.1≤p.terminal ∧ o.2≤p.terminal ∧
      (CountingStep.dyadic p.lifts).accepts (x,y) core ∧
      Nonempty (BandWitness p.edits p.horizon p.gaps p.radius N p.scaleFloor
        p.height p.bandError core o)

theorem Profile.coupling_mass_le {c d q n N : ℕ} (p : Profile c d q n)
    (hn : profileThreshold c d q≤n) (hN : 0<N) (ρ : Coupling N)
    (hρ : WitnessSupported p ρ) : ρ.mass≤(1/2:ℝ)^n := by
  classical
  rw [ρ.mass_eq_support]
  apply p.mass_le_geometric hn N hN ρ.support (fun e=>ρ.weight e.1 e.2)
  · intro e he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp (ρ.support_subset he)
    exact ρ.nonneg _ hx _ hy
  · exact ρ.support_row
  · intro e he
    obtain ⟨hgrid,hpos⟩ := Finset.mem_filter.mp he
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hgrid
    exact hρ _ hx _ hy hpos

noncomputable def witnessCapacity {c d q n : ℕ} (p : Profile c d q n) (N : ℕ) : ℝ :=
  sSup {m : ℝ | ∃ ρ : Coupling N, WitnessSupported p ρ ∧ m=ρ.mass}

theorem zero_mass_mem {c d q n : ℕ} (p : Profile c d q n) (N : ℕ) :
    (0:ℝ)∈{m : ℝ | ∃ ρ : Coupling N, WitnessSupported p ρ ∧ m=ρ.mass} := by
  refine ⟨Coupling.zero N,?_,?_⟩
  · intro x hx y hy hpos
    change (0:ℝ)<0 at hpos
    linarith
  · simp [Coupling.mass,Coupling.zero]

/-- A supremum over ALL admissible original-label pairings obeys the
same bound; no maximizing coupling or uniform witness choice is assumed. -/
theorem Profile.capacity_bounds {c d q n N : ℕ} (p : Profile c d q n)
    (hn : profileThreshold c d q≤n) (hN : 0<N) :
    0≤witnessCapacity p N ∧ witnessCapacity p N≤(1/2:ℝ)^n := by
  let S := {m : ℝ | ∃ ρ : Coupling N, WitnessSupported p ρ ∧ m=ρ.mass}
  have hz : (0:ℝ)∈S := zero_mass_mem p N
  have hupper : ∀ m∈S,m≤(1/2:ℝ)^n := by
    rintro m ⟨ρ,hρ,rfl⟩
    exact p.coupling_mass_le hn hN ρ hρ
  exact ⟨le_csSup ⟨_,hupper⟩ hz,csSup_le ⟨0,hz⟩ hupper⟩

theorem capacity_tendsto_zero (c d q : ℕ) (index : ℕ→ℕ)
    (p : ∀ N,Profile c d q (index N)) (hi : Tendsto index atTop atTop) :
    Tendsto (fun N=>witnessCapacity (p N) N) atTop (𝓝 0) := by
  have hn : ∀ᶠ N in atTop,profileThreshold c d q ≤ index N := hi.eventually_ge_atTop _
  have hN : ∀ᶠ N : ℕ in atTop,0<N := eventually_gt_atTop 0
  have hlo : ∀ᶠ N in atTop,0≤witnessCapacity (p N) N := by
    filter_upwards [hn,hN] with N hn hN
    exact ((p N).capacity_bounds hn hN).1
  have hup : ∀ᶠ N in atTop,witnessCapacity (p N) N≤(1/2:ℝ)^(index N) := by
    filter_upwards [hn,hN] with N hn hN
    exact ((p N).capacity_bounds hn hN).2
  exact squeeze_zero' hlo hup
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)).comp hi)

end CollatzConjecture.HV06WitnessDecay

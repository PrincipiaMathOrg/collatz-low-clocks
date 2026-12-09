import Collatz.Community.Ledger.Native113PhysicalPair

/-! Actual height-scaled cycle growth, removing the artificial169-minimum
restriction of the inherited32-state certificate. The checked domain uses
the count only through cap/H; its actual determinant, interval cuts and pair
weights are imported unchanged. The resulting estimate has no F71, prime,
Growth, supplied physical-coordinate or numerical-certificate hypothesis.
This supplies an inherited actual baseline for181 candidates; the stronger
1.40117 growth and full frozen profile validity remain OPEN.
All original actual-run, cancellation, cut, pair-weight and cap169 authors
retain credit. GPT-6.1-Sol. -/
namespace CollatzConjecture.HeightScaledCycleGrowth
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough CompleteRunNormalization
open ConsecutiveRunInterval ActualConsecutiveRunPoint ActualFastEndpoint FastEndpointFinite
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section

/-- Count and height enter the inherited finite domain only as their ratio. -/
theorem domain_scaled (p : Point) (H : ℝ) (cap : ℕ)
    (d : Domain p H cap) (hH : 20000≤H)
    (hload : (cap:ℝ)*20000≤169*H) : Domain p 20000 169 := by
  have hpos : 0<H := by linarith only [hH]
  have ht : 1/H≤(1:ℝ)/20000 := one_div_le_one_div_of_le (by norm_num) hH
  have hv : (cap:ℝ)/H≤(169:ℝ)/20000 :=
    (div_le_div_iff₀ hpos (by norm_num)).2 hload
  exact ⟨d.theta,⟨d.t.1,d.t.2.trans ht⟩,d.a0,d.a1,d.a2,d.h1,d.h2,
    ⟨d.v0.1,d.v0.2.trans hv⟩,⟨d.v1.1,d.v1.2.trans hv⟩,d.e0,d.e1⟩

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

/-- Every physical coordinate is derived from the actual two complete runs. -/
theorem actual_scaled_domain (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (H : ℝ) (hH : 20000≤H) (hload : ((heavy w).card:ℝ)*20000≤169*H)
    (hb : H≤height w s b) (hj : H≤height w s j) (hk : H≤height w s k) :
    Domain (actualPoint w s b j k) 20000 169 := by
  have d := actual_domain w ha hd hi s he0 he1 H (by linarith only [hH])
    hb hj hk (heavy w).card le_rfl
  exact domain_scaled _ H _ d hH hload

/-- The SAME checked pair bound applies to arbitrary cycle counts at the
corresponding heights. No169-count premise is used. -/
theorem actual_pair_bound (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (H : ℝ) (hH : 20000≤H) (hload : ((heavy w).card:ℝ)*20000≤169*H)
    (hb : H≤height w s b) (hj : H≤height w s j) (hk : H≤height w s k) :
    height w s k≤(pairBound (ActualCap169Pair.state w ha hd hi s b)
      (ActualCap169Pair.state w ha hd hi s j)
      (ActualCap169Pair.state w ha hd hi s k):ℝ)*height w s b := by
  have d := actual_scaled_domain w ha hd hi s he0 he1 H hH hload hb hj hk
  have hg := actual_pair_growth w ha hd hi s he0 he1
  have hf := actual_fast_margin w ha hd hi s he0 he1
    (hH.trans hb) (hH.trans hj) (hH.trans hk)
  have hp := ActualCap169Pair.point_pair_bound (actualPoint w s b j k) d hg.1 hg.2
    (ActualCap169Pair.state w ha hd hi s b) (ActualCap169Pair.state w ha hd hi s j)
    (ActualCap169Pair.state w ha hd hi s k)
    (ActualCap169Pair.state_spec w ha hd hi s b) (ActualCap169Pair.state_spec w ha hd hi s j)
    (ActualCap169Pair.state_spec w ha hd hi s k) hf
  exact (div_le_iff₀ (height_pos w ha hd hi s b)).mp hp

/-- A local alternative removes the total cycle count altogether. Only the
two actual complete-edge spans, normalized by their common start, matter. -/
theorem actual_domain_of_local_spans (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (hb : 20000≤height w s b) (hj : 20000≤height w s j) (hk : 20000≤height w s k)
    (hv0 : ((j-b:ℕ):ℝ)*20000≤169*height w s b)
    (hv1 : ((k-j:ℕ):ℝ)*20000≤169*height w s b) :
    Domain (actualPoint w s b j k) 20000 169 := by
  have d := actual_domain w ha hd hi s he0 he1 20000 (by norm_num)
    hb hj hk (heavy w).card le_rfl
  have h0 : 0<height w s b := height_pos w ha hd hi s b
  have hν0 : (actualPoint w s b j k).v0≤(169:ℝ)/20000 :=
    (div_le_div_iff₀ h0 (by norm_num)).2 hv0
  have hν1 : (actualPoint w s b j k).v1≤(169:ℝ)/20000 :=
    (div_le_div_iff₀ h0 (by norm_num)).2 hv1
  exact ⟨d.theta,d.t,d.a0,d.a1,d.a2,d.h1,d.h2,
    ⟨d.v0.1,hν0⟩,⟨d.v1.1,hν1⟩,d.e0,d.e1⟩

theorem pair_edge (s : Fin (heavy w).card) {b j k : ℕ}
    (he0 : edge w s b j) (he1 : edge w s j k)
    (H : ℝ) (hH : 20000≤H) (hload : ((heavy w).card:ℝ)*20000≤169*H)
    (hb : H≤height w s b) (hj : H≤height w s j) (hk : H≤height w s k) :
    height w s k≤Cap169PairWeights.edge (ActualCap169Pair.state w ha hd hi s b)
      (ActualCap169Pair.state w ha hd hi s j)
      (ActualCap169Pair.state w ha hd hi s k)*height w s b := by
  rw [←Cap169DataBridge.real_edge]
  exact actual_pair_bound w ha hd hi s he0 he1 H hH hload hb hj hk

/-- Arbitrary-length ACTUAL true-trough path, with one prefactor for the
whole interval. All local pair inequalities are internally discharged. -/
theorem high_segment (Hmin : ℝ) (hH : 20000≤Hmin)
    (hload : ((heavy w).card:ℝ)*20000≤169*Hmin)
    (s : Fin (heavy w).card) (a : ℕ → ℕ)
    (ht : ActualLastLowTrough.TroughIndices w s a)
    (b r : ℕ) (hbr : b≤r)
    (hh : ∀ k,b≤k → k≤r → Hmin≤height w s (a k)) :
    height w s (a r)≤(59581/50000:ℝ)*(73/50:ℝ)^(r-b)*height w s (a b) := by
  let H : ℕ → ℝ := fun n=>height w s (a (b+n))
  let st : ℕ → Fin 32 := fun n=>ActualCap169Pair.state w ha hd hi s (a (b+n))
  have hpos : ∀ n,0≤H n := fun n=>(height_pos w ha hd hi s (a (b+n))).le
  have hone : ∀ n,H (n+1)≤(317/200:ℝ)*H n := by
    intro n
    have h := ActualCap169Growth.one_edge w ha hd hi s (edge_of_troughIndices w s ht (b+n))
    simpa only [H,Nat.add_assoc] using h
  have hp : ∀ k,k+2≤r-b → H (k+2)≤
      Cap169PairWeights.edge (st k) (st (k+1)) (st (k+2))*H k := by
    intro k hk
    have h := pair_edge w ha hd hi s
      (edge_of_troughIndices w s ht (b+k)) (edge_of_troughIndices w s ht (b+k+1))
      Hmin hH hload (hh (b+k) (by omega) (by omega))
      (hh (b+k+1) (by omega) (by omega)) (hh (b+k+2) (by omega) (by omega))
    simpa only [H,st,Nat.add_assoc] using h
  have h := Cap169PairWeights.high_segment_growth H st hpos hone (r-b) hp
  simpa only [H,Nat.add_zero,Nat.add_sub_of_le hbr] using h

/-- Concrete actual growth for every candidate used by181. All such high
segments above22000 obey the inherited1.46 growth, with no growth premise. -/
theorem high_segment_181 (hc : (heavy w).card≤180)
    (s : Fin (heavy w).card) (a : ℕ → ℕ)
    (ht : ActualLastLowTrough.TroughIndices w s a)
    (b r : ℕ) (hbr : b≤r)
    (hh : ∀ k,b≤k → k≤r → (22000:ℝ)≤height w s (a k)) :
    height w s (a r)≤(59581/50000:ℝ)*(73/50:ℝ)^(r-b)*height w s (a b) := by
  have hm : ((heavy w).card:ℝ)≤180 := by exact_mod_cast hc
  exact high_segment w ha hd hi 22000 (by norm_num) (by linarith only [hm]) s a ht b r hbr hh

#print axioms domain_scaled
#print axioms actual_scaled_domain
#print axioms actual_pair_bound
#print axioms actual_domain_of_local_spans
#print axioms high_segment
#print axioms high_segment_181
end
end CollatzConjecture.HeightScaledCycleGrowth

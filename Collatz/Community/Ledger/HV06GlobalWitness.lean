import Collatz.Community.Ledger.HV06WitnessFrames

/-!
# Finite physical union over every actual unequal HV06 witness

The frame universe, its coverage and all inverse-slope costs are derived
in HV06WitnessFrames. This file combines them with the accepted unequal
bridge count. All good-cut scale and word budgets remain explicit.
-/

set_option maxHeartbeats 2000000

namespace CollatzConjecture.HV06GlobalWitness

open HV06WitnessFrames HV06PhysicalWitness HV06BridgeSpacing ForwardWordScripts Finset

variable {T G i j k : ℕ}

abbrev pre (c : WitnessCode T G i j k) := c.1
abbrev runA (c : WitnessCode T G i j k) := c.2.1
abbrev bridge (c : WitnessCode T G i j k) := c.2.2.1
abbrev runB (c : WitnessCode T G i j k) := c.2.2.2.1
abbrev post (c : WitnessCode T G i j k) := c.2.2.2.2

noncomputable def runScale (a : RunCode T) : ℝ := AdaptiveRestart.scale a.1.val a.2.val

def totalClock (c : WitnessCode T G i j k) : ℕ :=
  (pre c).leftClock+(runA c).1.val+(bridge c).leftClock+(runB c).1.val+(post c).leftClock

def totalOdds (c : WitnessCode T G i j k) : ℕ :=
  (pre c).leftOdds+(runA c).2.val+(bridge c).leftOdds+(runB c).2.val+(post c).leftOdds

noncomputable def totalScale (c : WitnessCode T G i j k) : ℝ :=
  AdaptiveRestart.scale (totalClock c) (totalOdds c)

noncomputable def saving (R : ℝ) (c : WitnessCode T G i j k) : ℝ :=
  (3:ℝ)^(bridge c).leftOdds * runScale (runB c) +
    6*R*((T+1:ℕ):ℝ)/(3:ℝ)^(runA c).2.val

structure Valid (R : ℝ) (N : ℕ) (Slo δ : ℝ) (c : WitnessCode T G i j k) : Prop where
  pre_slopes : (pre c).SlopeBound R
  post_slopes : (post c).SlopeBound R
  A_slope : runScale (runA c) ≤ R
  B_slope : runScale (runB c) ≤ R
  left_clock : (bridge c).leftClock ≤ T
  right_clock : (bridge c).rightClock ≤ T
  unequal : ((bridge c).leftClock,(bridge c).leftOdds) ≠
    ((bridge c).rightClock,(bridge c).rightOdds)
  slope_floor : Slo ≤ (N:ℝ)*totalScale c
  saving_le : saving R c ≤ δ

noncomputable def diameter (R : ℝ) (a : RunCode T) (h : runScale a ≤ R) : ℕ :=
  Classical.choose (exists_diameter (AdaptiveRestart.scale_pos a.1.val a.2.val) h)

theorem diameter_spec (R : ℝ) (a : RunCode T) (h : runScale a ≤ R) :
    R ≤ runScale a * diameter R a h ∧ (diameter R a h : ℝ)*runScale a ≤ 2*R :=
  Classical.choose_spec (exists_diameter (AdaptiveRestart.scale_pos a.1.val a.2.val) h)

theorem bridge_positive (c : Code T G j) :
    ∀ UV ∈ c.bridges, ∀ e∈UV.1,0<e := by
  intro UV hUV
  exact ((c.mem_bridges UV.1 UV.2).mp hUV).1

noncomputable def step (c : WitnessCode T G i j k) (R : ℝ) (hR : 0≤R)
    (hB : runScale (runB c) ≤ R) : CountingStep :=
  witnessSkeleton ((pre c).stages R hR) ((post c).stages R hR)
    (bridge c).bridges (runA c).1.val (runA c).2.val (runB c).1.val (runB c).2.val
    (diameter R (runB c) hB) R R hR (bridge_positive (bridge c))
    (diameter_spec R (runB c) hB).1

theorem totalScale_factor (c : WitnessCode T G i j k) :
    totalScale c = AdaptiveRestart.scale (pre c).leftClock (pre c).leftOdds *
      runScale (runA c) * AdaptiveRestart.scale (bridge c).leftClock (bridge c).leftOdds *
      runScale (runB c) * AdaptiveRestart.scale (post c).leftClock (post c).leftOdds := by
  simp only [totalScale,totalClock,totalOdds,scale_add,runScale]

theorem saving_nonneg (c : WitnessCode T G i j k) {R : ℝ} (hR : 0≤R) :
    0 ≤ saving R c := by
  unfold saving runScale AdaptiveRestart.scale
  positivity

theorem step_cost_raw (c : WitnessCode T G i j k) (R : ℝ) (hR : 0≤R)
    {N : ℕ} {Slo δ : ℝ} (h : Valid R N Slo δ c) :
    (step c R hR h.B_slope).cost ≤
      (((pre c).stages R hR).map CountingStep.cost).prod *
      (1+R/runScale (runA c)) *
      (((2:ℝ)^(bridge c).leftClock/3^(bridge c).leftOdds)/runScale (runB c)*saving R c) *
      (((post c).stages R hR).map CountingStep.cost).prod := by
  have hx := witnessSkeleton_cost_of_unequal
    ((pre c).stages R hR) ((post c).stages R hR) (bridge c).bridges (bridge c).template
    (runA c).1.val (runA c).2.val (runB c).1.val (runB c).2.val
    (diameter R (runB c) h.B_slope) (bridge c).leftClock (bridge c).leftOdds T R R R
    hR (bridge_positive (bridge c)) (diameter_spec R (runB c) h.B_slope).1
    (diameter_spec R (runB c) h.B_slope).2
    (by intro UV hUV; exact (((bridge c).mem_bridges UV.1 UV.2).mp hUV).2.2.2.2.1)
    (by intro UV hUV; exact (((bridge c).mem_bridges UV.1 UV.2).mp hUV).2.1)
    (by intro UV hUV; exact (((bridge c).mem_bridges UV.1 UV.2).mp hUV).2.2.2.2.2.1)
    (by
      intro UV hUV
      obtain ⟨_,hUs,_,hVs,_⟩ := ((bridge c).mem_bridges UV.1 UV.2).mp hUV
      rw [hUs,hVs]
      exact max_le h.left_clock h.right_clock)
    (by
      intro UV hUV
      obtain ⟨_,hUs,_,hVs,_,hUj,hVj⟩ := ((bridge c).mem_bridges UV.1 UV.2).mp hUV
      simpa only [hUs,hVs,hUj,hVj] using h.unequal)
  have he : 2*R*((3*(T+1):ℕ):ℝ) = 6*R*((T+1:ℕ):ℝ) := by push_cast; ring
  simpa only [step,runScale,saving,he] using hx

/-- The bridge inverse slope fills the omitted middle of the telescope. -/
theorem step_cost_telescope (c : WitnessCode T G i j k) (R : ℝ) (hR : 0≤R)
    {N : ℕ} {Slo δ : ℝ} (h : Valid R N Slo δ c) :
    (step c R hR h.B_slope).cost ≤
      (2*R)^(i+k+3)*2^(i+k)/totalScale c * saving R c := by
  have hp := Code.stages_cost (pre c) R hR h.pre_slopes
  have hq := Code.stages_cost (post c) R hR h.post_slopes
  have hA := common_cost_inverse (AdaptiveRestart.scale_pos (runA c).1.val (runA c).2.val) h.A_slope
  have hap := AdaptiveRestart.scale_pos (runA c).1.val (runA c).2.val
  have hbp := AdaptiveRestart.scale_pos (runB c).1.val (runB c).2.val
  have hpp := AdaptiveRestart.scale_pos (pre c).leftClock (pre c).leftOdds
  have hqp := AdaptiveRestart.scale_pos (post c).leftClock (post c).leftOdds
  have hsv := saving_nonneg c hR
  have hap' : 0<runScale (runA c) := hap
  have hbp' : 0<runScale (runB c) := hbp
  have hq0 : 0≤(((post c).stages R hR).map CountingStep.cost).prod := by
    rw [← chain_cost]
    exact (chain _).cost_nonneg
  change 1+R/runScale (runA c)≤2*R/runScale (runA c) at hA
  calc
    _ ≤ _ := step_cost_raw c R hR h
    _ ≤ ((2*R)^(i+1)*2^i/AdaptiveRestart.scale (pre c).leftClock (pre c).leftOdds) *
        (2*R/runScale (runA c)) *
        (((2:ℝ)^(bridge c).leftClock/3^(bridge c).leftOdds)/runScale (runB c)*saving R c) *
        ((2*R)^(k+1)*2^k/AdaptiveRestart.scale (post c).leftClock (post c).leftOdds) := by
      gcongr
    _ = _ := by
      rw [totalScale_factor]
      simp only [runScale,AdaptiveRestart.scale,pow_add,pow_succ]
      field_simp

theorem step_cost_uniform (K : ℕ) (c : WitnessCode T G i j k) (R : ℝ) (hR : 1≤R)
    (hbudget : i+j+k≤K) {N : ℕ} {Slo δ : ℝ} (hSlo : 0<Slo) (hδ : 0≤δ)
    (h : Valid R N Slo δ c) :
    (step c R (by linarith) h.B_slope).cost ≤
      ((2*R)^(K+3)*2^K*δ)*(N:ℝ)/Slo := by
  have hR0 : 0≤R := by linarith
  have htot : 0<totalScale c := AdaptiveRestart.scale_pos (totalClock c) (totalOdds c)
  have hinv : 1/totalScale c ≤ (N:ℝ)/Slo := by
    apply (div_le_div_iff₀ htot hSlo).mpr
    simpa only [one_mul,totalScale] using h.slope_floor
  have hpow : (2*R)^(i+k+3)*(2:ℝ)^(i+k) ≤ (2*R)^(K+3)*2^K := by
    apply mul_le_mul
    · exact pow_le_pow_right₀ (by linarith) (by omega)
    · exact pow_le_pow_right₀ (by norm_num) (by omega)
    · positivity
    · positivity
  calc
    _ ≤ (2*R)^(i+k+3)*2^(i+k)/totalScale c*saving R c :=
      step_cost_telescope c R hR0 h
    _ ≤ (2*R)^(K+3)*2^K/totalScale c*δ := by
      have hsv := saving_nonneg c hR0
      gcongr
      exact h.saving_le
    _ = ((2*R)^(K+3)*2^K*δ)*(1/totalScale c) := by ring
    _ ≤ ((2*R)^(K+3)*2^K*δ)*((N:ℝ)/Slo) := by gcongr
    _ = _ := by ring

/-- Concrete data of an actual five-piece word pair. No finite code,
transition membership, fiber count or capacity bound is supplied. -/
structure RawWitness (K T G : ℕ) (R : ℝ) (N : ℕ) (Slo : ℝ) (v o : ℕ×ℕ) where
  p : List ℕ
  p' : List ℕ
  A : List ℕ
  U : List ℕ
  V : List ℕ
  B : List ℕ
  q : List ℕ
  q' : List ℕ
  prefix_script : EditScript p p'
  bridge_script : EditScript U V
  suffix_script : EditScript q q'
  edit_budget : prefix_script.cost+bridge_script.cost+suffix_script.cost ≤ K
  left_clock : (p++A++U++B++q).sum ≤ T
  right_clock : (p'++A++V++B++q').sum ≤ T
  gaps : ∀ a∈(p++A++U++B++q)++(p'++A++V++B++q'),0<a ∧ a≤G
  run_budgets : RunBudgets R (p++A++U++B++q)
  left_path : AffineWord (p++A++U++B++q) v.1 o.1
  right_path : AffineWord (p'++A++V++B++q') v.2 o.2
  terminal_odd : Odd o.1
  unequal : (U.sum,U.length) ≠ (V.sum,V.length)
  slope_floor : Slo ≤ (N:ℝ)*AdaptiveRestart.scale (p++A++U++B++q).sum (p++A++U++B++q).length

structure WordWitness (K T G : ℕ) (R : ℝ) (N : ℕ) (Slo δ : ℝ) (v o : ℕ×ℕ)
    extends RawWitness K T G R N Slo v o where
  saving_le : (3:ℝ)^U.length*AdaptiveRestart.scale B.sum B.length+
    6*R*((T+1:ℕ):ℝ)/(3:ℝ)^A.length ≤ δ

variable {K N : ℕ} {R Slo δ : ℝ} {v o : ℕ×ℕ}

theorem WordWitness.prefix_budget (w : WordWitness K T G R N Slo δ v o) : RunBudgets R w.p :=
  w.run_budgets.subword (p := []) (q := w.A++w.U++w.B++w.q) (by simp [List.append_assoc])

theorem WordWitness.suffix_budget (w : WordWitness K T G R N Slo δ v o) : RunBudgets R w.q :=
  w.run_budgets.subword (p := w.p++w.A++w.U++w.B) (q := []) (by simp [List.append_assoc])

theorem WordWitness.encoded_valid (w : WordWitness K T G R N Slo δ v o)
    (c : WitnessCode T G i j k) (hc : WitnessRealizes c w.p w.p' w.A w.U w.V w.B w.q w.q') :
    Valid R N Slo δ c := by
  obtain ⟨hp,hAs,hAj,hb,hBs,hBj,hq⟩ := hc
  obtain ⟨hps,_,hpj,_⟩ := Code.realizes_shape hp
  obtain ⟨hUs,hVs,hUj,hVj⟩ := Code.realizes_shape hb
  obtain ⟨hqs,_,hqj,_⟩ := Code.realizes_shape hq
  have htotS : (w.p++w.A++w.U++w.B++w.q).sum=totalClock c := by
    simp [totalClock,List.sum_append,hps,hAs,hUs,hBs,hqs,Nat.add_assoc]
  have htotJ : (w.p++w.A++w.U++w.B++w.q).length=totalOdds c := by
    simp [totalOdds,List.length_append,hpj,hAj,hUj,hBj,hqj,Nat.add_assoc]
  refine ⟨Code.realizes_slope_bound hp w.prefix_budget,Code.realizes_slope_bound hq w.suffix_budget,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · have hA := (w.run_budgets w.p w.A (w.U++w.B++w.q) (by simp [List.append_assoc])).2
    simpa only [runScale,← hAs,← hAj] using hA
  · have hB := (w.run_budgets (w.p++w.A++w.U) w.B w.q (by simp [List.append_assoc])).2
    simpa only [runScale,← hBs,← hBj] using hB
  · have hh := w.left_clock
    simp only [List.sum_append] at hh
    rw [← hUs]
    omega
  · have hh := w.right_clock
    simp only [List.sum_append] at hh
    rw [← hVs]
    omega
  · simpa only [← hUs,← hVs,← hUj,← hVj] using w.unequal
  · simpa only [totalScale,← htotS,← htotJ] using w.slope_floor
  · simpa only [saving,runScale,← hUj,← hBs,← hBj,← hAj] using w.saving_le

theorem affine_five_split (p A U B q : List ℕ) {x y : ℕ}
    (h : AffineWord (p++A++U++B++q) x y) :
    ∃ x1 x2 x3 x4, AffineWord p x x1 ∧ AffineWord A x1 x2 ∧
      AffineWord U x2 x3 ∧ AffineWord B x3 x4 ∧ AffineWord q x4 y := by
  have h' : AffineWord (p++(A++(U++(B++q)))) x y := by
    simpa only [List.append_assoc] using h
  obtain ⟨x1,hp,hr⟩ := affine_split p _ h'
  obtain ⟨x2,hA,hr⟩ := affine_split A _ hr
  obtain ⟨x3,hU,hr⟩ := affine_split U _ hr
  obtain ⟨x4,hB,hq⟩ := affine_split B q hr
  exact ⟨x1,x2,x3,x4,hp,hA,hU,hB,hq⟩

theorem chain_append_accepts (p q : List CountingStep) (v m o : ℕ×ℕ)
    (hp : (chain p).accepts v m) (hq : (chain q).accepts m o) :
    (chain (p++q)).accepts v o := by
  induction p generalizing v with
  | nil => have he : v=m := hp; simpa only [List.nil_append,he] using hq
  | cons a p ih =>
    obtain ⟨z,haz,hpz⟩ := hp
    exact ⟨z,haz,ih z hpz⟩

theorem WordWitness.encoded_accepts (w : WordWitness K T G R N Slo δ v o)
    (hR : 0≤R) (c : WitnessCode T G i j k)
    (hc : WitnessRealizes c w.p w.p' w.A w.U w.V w.B w.q w.q')
    (hB : runScale (runB c) ≤ R) : (step c R hR hB).accepts v o := by
  obtain ⟨hp,hAs,hAj,hb,hBs,hBj,hq⟩ := hc
  have hpos : ∀ e∈w.p++w.A++w.U++w.B++w.q,0<e := by
    intro e he
    exact (w.gaps e (List.mem_append.mpr (Or.inl he))).1
  have hpos' : ∀ e∈w.p'++w.A++w.V++w.B++w.q',0<e := by
    intro e he
    exact (w.gaps e (List.mem_append.mpr (Or.inr he))).1
  have hp0 : ∀ e∈w.p,0<e := fun e he => hpos e (by simp [he])
  have hp0' : ∀ e∈w.p',0<e := fun e he => hpos' e (by simp [he])
  have hq0 : ∀ e∈w.q,0<e := fun e he => hpos e (by simp [he])
  have hq0' : ∀ e∈w.q',0<e := fun e he => hpos' e (by simp [he])
  have hA0 : ∀ e∈w.A,0<e := fun e he => hpos e (by simp [he])
  have hU0 : ∀ e∈w.U,0<e := fun e he => hpos e (by simp [he])
  have hV0 : ∀ e∈w.V,0<e := fun e he => hpos' e (by simp [he])
  have hB0 : ∀ e∈w.B,0<e := fun e he => hpos e (by simp [he])
  obtain ⟨x1,x2,x3,x4,hpx,hAx,hUx,hBx,hqx⟩ := affine_five_split _ _ _ _ _ w.left_path
  obtain ⟨y1,y2,y3,y4,hpy,hAy,hVy,hBy,hqy⟩ := affine_five_split _ _ _ _ _ w.right_path
  have hx4 : Odd x4 := FirstHitOddWords.positive_affineWord_source_odd hqx hq0 w.terminal_odd
  have hleft' : AffineWord (w.p++(w.A++(w.U++(w.B++w.q)))) v.1 o.1 := by
    simpa only [List.append_assoc] using w.left_path
  obtain ⟨x,hp',hrest⟩ := affine_split w.p _ hleft'
  have he : x=x1 := by
    have h1 := affineWord_formula hp'
    have h2 := affineWord_formula hpx
    have hn : 0<2^w.p.sum := by positivity
    nlinarith [h1.trans h2.symm]
  have hx1 : Odd x1 := by
    rw [← he]
    exact FirstHitOddWords.positive_affineWord_source_odd hrest
      (fun e he => hpos e (by simp only [List.mem_append] at *; tauto)) w.terminal_odd
  have hpre := Code.stages_accepts hR hp w.prefix_budget hp0 hp0' v (x1,y1) hpx hpy hx1
  have hpost := Code.stages_accepts hR hq w.suffix_budget hq0 hq0' (x4,y4) o hqx hqy w.terminal_odd
  let trace : PairedWordTrace w.A w.U w.V w.B x4 y4 :=
    ⟨x1,y1,x2,y2,x3,y3,hAx,hAy,hUx,hVy,hBx,hBy⟩
  let cert : WitnessCertificate (runA c).1.val (runA c).2.val (runB c).1.val (runB c).2.val
      R R w.U w.V (x1,y1) (x4,y4) :=
    ⟨w.A,w.B,trace,rfl,rfl,hA0,hB0,hAs,hAj,hBs,hBj,
      (w.run_budgets w.p w.A (w.U++w.B++w.q) (by simp [List.append_assoc])).1,
      (w.run_budgets (w.p++w.A++w.U) w.B w.q (by simp [List.append_assoc])).1⟩
  have hbridge : (w.U,w.V)∈(bridge c).bridges := Code.realizes_mem_bridges hb hU0 hV0
  let UV : (bridge c).bridges := ⟨(w.U,w.V),hbridge⟩
  refine ⟨UV,Finset.mem_univ _,?_⟩
  apply chain_append_accepts ((pre c).stages R hR) _ v (x1,y1) o hpre
  exact ⟨(x4,y4),⟨⟨cert⟩,hx4⟩,hpost⟩

/-- The actual source pair supplies its own script and witness. The full
finite code and accepted physical transition are constructed here. -/
theorem WordWitness.cover (w : WordWitness K T G R N Slo δ v o) (hR : 0≤R) :
    ∃ c : WitnessUniverse K T G, ∃ h : Valid R N Slo δ c.2,
      (step c.2 R hR h.B_slope).accepts v o := by
  obtain ⟨c,hc⟩ := actual_witness_cover K T G w.p w.p' w.A w.U w.V w.B w.q w.q'
    w.prefix_script w.bridge_script w.suffix_script w.edit_budget w.left_clock w.right_clock w.gaps
  let hv := w.encoded_valid c.2 hc
  exact ⟨c,hv,w.encoded_accepts hR c.2 hc hv.B_slope⟩

abbrev GoodCode (K T G : ℕ) (R : ℝ) (N : ℕ) (Slo δ : ℝ) :=
  {c : WitnessUniverse K T G // Valid R N Slo δ c.2}

def familyBound (K T G : ℕ) : ℕ :=
  (K+1)^3*(T+1)^(2*K+10)*(G+1)^(2*K)

/-- Global physical bound for the entire adaptively chosen witness union.
Its support hypothesis contains only actual words/scripts/paths and finite
numeric good-cut budgets. The finite cover, family cardinality, bridge sum,
dyadic multiplicities and every physical source fiber are all derived. -/
theorem global_physical_capacity (K T G E M N : ℕ) (R Slo δ : ℝ)
    (hR : 1≤R) (hSlo : 0<Slo) (hδ : 0≤δ) (hN : 0<N)
    (P : Finset (ℕ×ℕ)) (π : (ℕ×ℕ)→ℝ) (hπ : ∀ e∈P,0≤π e)
    (hrow : ∀ x, ∑ e∈P.filter (fun e=>e.1=x),π e ≤ 1/(N:ℝ))
    (hP : ∀ v∈P, ∃ core o : ℕ×ℕ, o.1≤M ∧ o.2≤M ∧
      (CountingStep.dyadic E).accepts v core ∧
      Nonempty (WordWitness K T G R N Slo δ core o)) :
    ∑ e∈P,π e ≤
      ((E+1:ℕ):ℝ)^2*((M+1:ℕ):ℝ)^2*(familyBound K T G:ℝ)*
        (2*R)^(K+3)*2^K*δ/Slo := by
  classical
  have hR0 : 0≤R := by linarith
  let I := (Finset.univ : Finset (GoodCode K T G R N Slo δ))
  let f : GoodCode K T G R N Slo δ → CountingStep :=
    fun c => step c.val.2 R hR0 c.property.B_slope
  let D : ℝ := (2*R)^(K+3)*2^K*δ
  let b : GoodCode K T G R N Slo δ → ℝ := fun _=>D*(N:ℝ)/Slo
  let O := (Finset.range (M+1)).product (Finset.range (M+1))
  have hcost : ∀ c∈I,(f c).cost≤b c := by
    intro c _
    exact step_cost_uniform K c.val.2 R hR c.val.1.property hSlo hδ c.property
  have hcover : ∀ v∈P, ∃ o∈O,
      ((CountingStep.dyadic E).comp (CountingStep.alternatives I f)).accepts v o := by
    intro v hv
    obtain ⟨core,o,ho1,ho2,hlift,⟨w⟩⟩ := hP v hv
    obtain ⟨c,hc,hacc⟩ := w.cover hR0
    refine ⟨o,Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,
      core,hlift,⟨c,hc⟩,Finset.mem_univ _,hacc⟩
  have hcap := physical_capacity_with_costs I f b hcost E N hN P O π hπ hrow hcover
  have hcardN : Fintype.card (GoodCode K T G R N Slo δ) ≤ familyBound K T G :=
    (Fintype.card_subtype_le _).trans (witness_universe_card K T G)
  have hcard : (Fintype.card (GoodCode K T G R N Slo δ):ℝ)≤familyBound K T G := by
    exact_mod_cast hcardN
  have hn : (N:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hS : Slo≠0 := hSlo.ne'
  have hD : 0≤D := by dsimp [D]; positivity
  have hO : O.card=(M+1)^2 := by
    change ((Finset.range (M+1)).product (Finset.range (M+1))).card=(M+1)^2
    exact (Finset.card_product _ _).trans (by simp [pow_two])
  calc
    _ ≤ _ := hcap
    _ = ((E+1:ℕ):ℝ)^2*((M+1:ℕ):ℝ)^2*
        (Fintype.card (GoodCode K T G R N Slo δ):ℝ)*D/Slo := by
      rw [hO,Nat.cast_pow]
      simp only [I,b,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      field_simp
    _ ≤ ((E+1:ℕ):ℝ)^2*((M+1:ℕ):ℝ)^2*(familyBound K T G:ℝ)*D/Slo := by
      gcongr
    _ = _ := by dsimp [D]; ring

theorem coarse_log_three_bounds :
    (3/2:ℝ)≤Real.logb 2 3 ∧ Real.logb 2 3≤(8/5:ℝ) := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3≤3^2)
  have hu := Real.log_le_log (by positivity : (0:ℝ)<3^5) (by norm_num : (3:ℝ)^5≤2^8)
  rw [Real.log_pow,Real.log_pow] at hl hu
  unfold Real.logb
  constructor
  · apply (le_div_iff₀ h2).mpr
    norm_num at hl
    linarith
  · apply (div_le_iff₀ h2).mpr
    norm_num at hu
    linarith

theorem scale_eq_rpow (s j : ℕ) :
    AdaptiveRestart.scale s j = (2:ℝ)^(Real.logb 2 3*(j:ℝ)-(s:ℝ)) := by
  unfold AdaptiveRestart.scale
  rw [Real.rpow_sub (by norm_num),Real.rpow_mul (by norm_num)]
  simp only [Real.rpow_natCast,Real.rpow_logb (by norm_num : (0:ℝ)<2)
    (by norm_num : (2:ℝ)≠1) (by norm_num : (0:ℝ)<3)]

theorem three_mul_scale_eq_rpow (u s j : ℕ) :
    (3:ℝ)^u*AdaptiveRestart.scale s j =
      (2:ℝ)^(Real.logb 2 3*((u:ℝ)+(j:ℝ))-(s:ℝ)) := by
  have he : (3:ℝ)^u*AdaptiveRestart.scale s j=AdaptiveRestart.scale s (u+j) := by
    unfold AdaptiveRestart.scale
    rw [pow_add]
    ring
  rw [he,scale_eq_rpow,Nat.cast_add]

theorem inverse_three_eq_rpow (j : ℕ) :
    1/(3:ℝ)^j=(2:ℝ)^(-(Real.logb 2 3*(j:ℝ))) := by
  rw [Real.rpow_neg (by norm_num),Real.rpow_mul (by norm_num)]
  simp only [Real.rpow_natCast,Real.rpow_logb (by norm_num : (0:ℝ)<2)
    (by norm_num : (2:ℝ)≠1) (by norm_num : (0:ℝ)<3),one_div]

/-- The exponential witness saving follows from the actual .49/.51 bands
and positive-gap u≤r. No separate bridge typicality is required. -/
theorem saving_le_dyadic (sA jA sB jB r u T : ℕ) (H B R : ℝ)
    (hB : 0≤B) (hR : 0≤R)
    (hA : 100*H≤(sA:ℝ)) (hBlen : 100*H≤(sB:ℝ))
    (hAband : (49/100:ℝ)*sA-B≤jA) (hBband : (jB:ℝ)≤(51/100:ℝ)*sB+B)
    (hu : u≤r) (hr : (r:ℝ)≤(sB:ℝ)/10) :
    (3:ℝ)^u*AdaptiveRestart.scale sB jB+6*R*((T+1:ℕ):ℝ)/(3:ℝ)^jA ≤
      (2:ℝ)^(2*B)*((2:ℝ)^(-2*H)+6*R*((T+1:ℕ):ℝ)*(2:ℝ)^(-70*H)) := by
  obtain ⟨hαlo,hαhi⟩ := coarse_log_three_bounds
  have huR : (u:ℝ)≤r := by exact_mod_cast hu
  have hprod := mul_le_mul_of_nonneg_right hαhi
    (by positivity : 0≤(u:ℝ)+(jB:ℝ))
  have hBexp : Real.logb 2 3*((u:ℝ)+(jB:ℝ))-(sB:ℝ)≤-2*H+2*B := by
    have hs : (0:ℝ) ≤ sB := Nat.cast_nonneg _
    nlinarith
  have hfirst : (3:ℝ)^u*AdaptiveRestart.scale sB jB≤(2:ℝ)^(-2*H+2*B) := by
    rw [three_mul_scale_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hBexp
  have hprodA := mul_le_mul_of_nonneg_right hαlo (Nat.cast_nonneg jA : (0:ℝ)≤jA)
  have hAexp : -(Real.logb 2 3*(jA:ℝ))≤-70*H+2*B := by
    have hs : (0:ℝ) ≤ sA := Nat.cast_nonneg _
    nlinarith
  have hsecond : 1/(3:ℝ)^jA≤(2:ℝ)^(-70*H+2*B) := by
    rw [inverse_three_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hAexp
  have hsum := add_le_add hfirst
    (mul_le_mul_of_nonneg_left hsecond (by positivity : 0≤6*R*((T+1:ℕ):ℝ)))
  rw [Real.rpow_add (by norm_num),Real.rpow_add (by norm_num)] at hsum
  convert hsum using 1 <;> ring

noncomputable def dyadicSaving (T : ℕ) (H B R : ℝ) : ℝ :=
  (2:ℝ)^(2*B)*((2:ℝ)^(-2*H)+6*R*((T+1:ℕ):ℝ)*(2:ℝ)^(-70*H))

structure BandWitness (K T G : ℕ) (R : ℝ) (N : ℕ) (Slo H D : ℝ) (v o : ℕ×ℕ)
    extends RawWitness K T G R N Slo v o where
  A_long : 100*H≤(A.sum:ℝ)
  B_long : 100*H≤(B.sum:ℝ)
  A_band : (49/100:ℝ)*A.sum-D≤A.length
  B_band : (B.length:ℝ)≤(51/100:ℝ)*B.sum+D
  bridge_short : (U.sum:ℝ)≤(B.sum:ℝ)/10

noncomputable def BandWitness.toWordWitness {H D : ℝ}
    (w : BandWitness K T G R N Slo H D v o) (hD : 0≤D) (hR : 0≤R) :
    WordWitness K T G R N Slo (dyadicSaving T H D R) v o where
  toRawWitness := w.toRawWitness
  saving_le := saving_le_dyadic w.A.sum w.A.length w.B.sum w.B.length w.U.sum w.U.length T H D R
    hD hR w.A_long w.B_long w.A_band w.B_band
    (positive_length_le_sum w.U (fun e he => (w.gaps e (by simp [he])).1)) w.bridge_short

/-- All source-dependent witnesses satisfying the stated concrete bands,
not a hypothesized small-mass union, obey this uniform physical bound. -/
theorem global_band_capacity (K T G E M N : ℕ) (R Slo H D : ℝ)
    (hR : 1≤R) (hSlo : 0<Slo) (hD : 0≤D) (hN : 0<N)
    (P : Finset (ℕ×ℕ)) (π : (ℕ×ℕ)→ℝ) (hπ : ∀ e∈P,0≤π e)
    (hrow : ∀ x, ∑ e∈P.filter (fun e=>e.1=x),π e ≤ 1/(N:ℝ))
    (hP : ∀ v∈P, ∃ core o : ℕ×ℕ, o.1≤M ∧ o.2≤M ∧
      (CountingStep.dyadic E).accepts v core ∧
      Nonempty (BandWitness K T G R N Slo H D core o)) :
    ∑ e∈P,π e ≤
      ((E+1:ℕ):ℝ)^2*((M+1:ℕ):ℝ)^2*(familyBound K T G:ℝ)*
        (2*R)^(K+3)*2^K*dyadicSaving T H D R/Slo := by
  have hR0 : 0≤R := by linarith
  apply global_physical_capacity K T G E M N R Slo (dyadicSaving T H D R)
    hR hSlo (by unfold dyadicSaving; positivity) hN P π hπ hrow
  intro v hv
  obtain ⟨core,o,ho1,ho2,hlift,⟨w⟩⟩ := hP v hv
  exact ⟨core,o,ho1,ho2,hlift,⟨w.toWordWitness hD hR0⟩⟩

end CollatzConjecture.HV06GlobalWitness

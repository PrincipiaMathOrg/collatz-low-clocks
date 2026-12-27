import Collatz.Community.Ledger.SymbolicCombinedCompactNow
import Collatz.Community.Ledger.SymbolicMergerClocks

namespace CollatzConjecture.SymbolicCompactTrialNow
open SymbolicAffineFairBits SymbolicAffinePotential SymbolicCombinedCompactNow
open SymbolicMergerClocks (cleanup_bits)
open Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

def absorbed (s : State) : Prop := s=(0,0)
abbrev MCap := cap absorbed

private theorem absorbed_compact (s : State) (h : absorbed s) : compact s := by
  have hs : s=(0,0) := h
  subst s
  norm_num [compact,V,carry]

private theorem zero_trace (w : List Bool) : trace (0,0) w=(0,0) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h : next (0,0) b=(0,0) := by cases b <;> norm_num [next]
    simpa only [trace,h] using ih

private theorem trace_app (s : State) (u v : List Bool) :
    trace s (u++v)=trace (trace s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => exact ih (next s b)

theorem successful_trial (s : State) (hc : compact s) :
    ∃ w : List Bool, w.length=127 ∧ trace s w=(0,0) := by
  rcases s with ⟨q,e⟩
  rcases hc with ⟨hq,hV⟩
  change q=0 at hq
  subst q
  have hv : Real.sqrt |(e:ℝ)|≤5340 := by simpa [V,carry] using hV
  have hx : |(e:ℝ)|≤5340^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hv) (show 0≤5340+Real.sqrt |(e:ℝ)| by positivity)
    nlinarith [Real.sq_sqrt (abs_nonneg (e:ℝ))]
  have ha : (e.natAbs:ℝ)=|(e:ℝ)| := by
    cases e with
    | ofNat n => simp
    | negSucc n =>
      simp
      rw [abs_of_nonpos (show (-1:ℝ) + -(n:ℝ)≤0 by linarith [show 0≤(n:ℝ) by positivity])]
      ring
  have hb : (e.natAbs:ℝ)<(2:ℝ)^25 := by rw [ha]; norm_num at hx ⊢; linarith
  have he : e.natAbs<2^25 := by exact_mod_cast hb
  obtain ⟨l,hl,hle⟩ := cleanup_bits e 25 he
  rcases hl with ⟨r,hr⟩
  obtain ⟨w,hw,hf⟩ := word_exists (0,e) r l
  have h₀ := hr 0
  have h₁ := hr 1
  have habs : trace (0,e) w=(0,0) := by
    apply trace_absorbs (0,e) r w hf
    · simpa [hw,other] using h₀
    · simpa [hw,other] using h₁
  refine ⟨w++List.replicate (127-l) false,?_,?_⟩
  · simp only [List.length_append,List.length_replicate,hw]
    omega
  · rw [trace_app,habs,zero_trace]

private theorem q_step (s : State) (b : Bool) :
    (next s b).1 ≤ s.1+1 := by
  rcases s with ⟨q,e⟩
  by_cases he : e%2=0
  · cases b <;> simp [next,he]
  · by_cases hq : q=0 <;> cases b <;> simp [next,he,hq] <;> omega

private theorem V_step (s : State) (b : Bool) : V (next s b)+1≤2*(V s+1) := by
  cases b
  · have h := even_bit s
    norm_num [alpha] at h
    linarith [V_nonneg s]
  · have h := odd_bit s
    norm_num [beta] at h
    linarith [V_nonneg s]

theorem trial_growth (s : State) (w : List Bool) :
    (trace s w).1 ≤ s.1+w.length ∧ V (trace s w)+1≤2^w.length*(V s+1) := by
  induction w generalizing s with
  | nil => simp [trace]
  | cons b w ih =>
    have h := ih (next s b)
    have hq := q_step s b
    have hv := mul_le_mul_of_nonneg_left (V_step s b) (show 0≤(2:ℝ)^w.length by positivity)
    simp only [trace,List.length_cons,pow_succ]
    constructor
    · omega
    · linarith [h.2,hv]

private theorem cap_step_le (stop : State → Prop) (n : ℕ) (s : State) :
    cap stop (n+1) s≤1+(cap stop n (next s false)+cap stop n (next s true))/2 := by
  by_cases hs : stop s
  · simp only [cap,hs,if_true]
    linarith [(cap_bounds stop n (next s false)).1,(cap_bounds stop n (next s true)).1]
  · simp [cap,hs]

/-- A finite complete word tree with all leaf costs bounded by X
has cap at most its depth plus X. -/
private theorem tree_bound (stop : State → Prop) (n m : ℕ) (s : State) (X : ℝ)
    (hall : ∀ w : List Bool, w.length=n → cap stop m (trace s w)≤X) :
    cap stop (m+n) s≤(n:ℝ)+X := by
  induction n generalizing s with
  | zero => simpa [trace] using hall [] rfl
  | succ n ih =>
    have h0 := ih (next s false) (fun w hw => hall (false::w) (by simp [hw]))
    have h1 := ih (next s true) (fun w hw => hall (true::w) (by simp [hw]))
    have h := cap_step_le stop (m+n) s
    rw [Nat.add_succ]
    push_cast
    linarith

/-- One designated zero leaf saves its exact fair word mass, without
any infinite stopping-time or independence assumption. -/
private theorem tree_discount (stop : State → Prop) (n m : ℕ) (s : State) (X : ℝ)
    (hall : ∀ w : List Bool, w.length=n → cap stop m (trace s w)≤X)
    (v : List Bool) (hv : v.length=n) (hz : cap stop m (trace s v)=0) :
    cap stop (m+n) s≤(n:ℝ)+(1-(1/2:ℝ)^n)*X := by
  induction n generalizing s v with
  | zero =>
    have h : v=[] := List.length_eq_zero_iff.mp hv
    subst v
    simp [trace] at hz
    simpa using hz.le
  | succ n ih =>
    cases v with
    | nil => simp at hv
    | cons b v =>
      have hv' : v.length=n := by simpa using hv
      let P := (1/2:ℝ)^n
      have h0 : ∀ w : List Bool, w.length=n → cap stop m (trace (next s false) w)≤X :=
        fun w hw => hall (false::w) (by simp [hw])
      have h1 : ∀ w : List Bool, w.length=n → cap stop m (trace (next s true) w)≤X :=
        fun w hw => hall (true::w) (by simp [hw])
      have h := cap_step_le stop (m+n) s
      rw [Nat.add_succ,pow_succ]
      push_cast
      cases b
      · have hd := ih (next s false) h0 v hv' hz
        have hb := tree_bound stop n m (next s true) X h1
        linarith
      · have hd := ih (next s true) h1 v hv' hz
        have hb := tree_bound stop n m (next s false) X h0
        linarith

def K : ℝ := 19*127+(17/128:ℝ)*(2^127*5341+9186)
def p : ℝ := (1/2)^127

private theorem K_nonneg : 0≤K := by norm_num [K]
private theorem p_pos : 0<p := by norm_num [p]
private theorem p_le_one : p≤1 := by norm_num [p]

/-- Finite strong clock induction, avoiding any supremum over states
or integrability assumptions. M is a fixed allowance for H. -/
theorem strong_cap (H : ℕ) (hH : 0<H) (h : ℕ) (hh : h≤H) (s : State) :
    MCap h s≤D h s+(127+K)*Real.sqrt (H:ℝ)/p := by
  let R := Real.sqrt (H:ℝ)
  let M := (127+K)*R/p
  change MCap h s≤D h s+M
  have hR : 1≤R := by
    have h1 : (1:ℝ)≤H := by exact_mod_cast (show 1≤H by omega)
    simpa [R] using Real.sqrt_le_sqrt h1
  have hM0 : 0≤M := div_nonneg (mul_nonneg (by linarith [K_nonneg]) (by linarith)) p_pos.le
  have hMR : p*M=(127+K)*R := by dsimp [M]; field_simp [ne_of_gt p_pos]
  have hM127 : 127≤M := by
    have hp := mul_le_mul_of_nonneg_right p_le_one hM0
    have hr := mul_le_mul_of_nonneg_left hR (show 0≤127+K by linarith [K_nonneg])
    linarith [K_nonneg]
  induction h using Nat.strong_induction_on generalizing s with
  | ind h ih =>
    cases h with
    | zero => simpa [MCap,D,cap] using hM0
    | succ h =>
      by_cases hc : compact s
      · have hD : D (h+1) s=0 := by simp [D,cap,hc]
        rw [hD,zero_add]
        by_cases hs : h+1<127
        · have hc' := (cap_bounds absorbed (h+1) s).2
          have hlt : ((h+1:ℕ):ℝ)≤127 := by exact_mod_cast (show h+1≤127 by omega)
          linarith
        · let m : ℕ := h+1-127
          have hm : m+127=h+1 := by dsimp [m]; omega
          have hmlt : m<h+1 := by dsimp [m]; omega
          have hmH : m≤H := by omega
          have hall : ∀ w : List Bool, w.length=127 → MCap m (trace s w)≤K*R+M := by
            intro w hw
            have hih := ih m hmlt hmH (trace s w)
            have hg := trial_growth s w
            have hq : (trace s w).1 ≤ 127 := by rw [hw,hc.1] at hg; omega
            have hqR : ((trace s w).1:ℝ)≤127 := by exact_mod_cast hq
            have hV := mul_le_mul_of_nonneg_left (show V s+1≤5341 by linarith [hc.2])
              (show 0≤(2:ℝ)^127 by positivity)
            have hv : V (trace s w)≤(2:ℝ)^127*5341 := by rw [hw] at hg; linarith [hg.2]
            have hb : D m (trace s w)≤K*R := by
              by_cases hm0 : m=0
              · simpa [hm0,D,cap] using (mul_nonneg K_nonneg (show 0≤R by linarith))
              · have hdm := compact_cap_sqrt m (trace s w) (by omega)
                have hsqrt : Real.sqrt (m:ℝ)≤R := by
                  apply Real.sqrt_le_sqrt
                  exact_mod_cast hmH
                have hcoef : 19*((trace s w).1:ℝ)+(17/128:ℝ)*(V (trace s w)+9186)≤K := by
                  unfold K
                  linarith
                have hc0 : 0≤19*((trace s w).1:ℝ)+(17/128:ℝ)*(V (trace s w)+9186) := by linarith [V_nonneg (trace s w),show 0≤((trace s w).1:ℝ) by positivity]
                have h1 := mul_le_mul_of_nonneg_right hsqrt hc0
                have h2 := mul_le_mul_of_nonneg_left hcoef (show 0≤R by linarith)
                calc
                  _ ≤ _ := hdm
                  _ ≤ _ := h1
                  _ ≤ K*R := by linarith
            linarith
          obtain ⟨w,hw,hz⟩ := successful_trial s hc
          have hzero : MCap m (trace s w)=0 := by
            rw [hz]
            cases m <;> simp [MCap,cap,absorbed]
          have hd := tree_discount absorbed 127 m s (K*R+M) hall w hw hzero
          rw [hm] at hd
          change MCap (h+1) s≤_ at hd
          have hd' : MCap (h+1) s≤127+(1-p)*(K*R+M) := by
            simpa only [Nat.cast_ofNat,p] using hd
          have hkR : 0≤K*R := mul_nonneg K_nonneg (by linarith)
          have hpKR := mul_nonneg p_pos.le hkR
          linarith
      · have ha : ¬absorbed s := fun ha => hc (absorbed_compact s ha)
        have h0 := ih h (by omega) (show h≤H by omega) (next s false)
        have h1 := ih h (by omega) (show h≤H by omega) (next s true)
        change cap absorbed (h+1) s≤cap compact (h+1) s+M
        simp only [cap,ha,hc,if_false]
        linarith

/-- The finite expected capped equal-clock symbolic merger time
is bounded by a constant times sqrt(H) for every signed state. -/
theorem merger_cap_sqrt (H : ℕ) (s : State) (hH : 0<H) :
    MCap H s≤Real.sqrt (H:ℝ)*(19*(s.1:ℝ)+(17/128:ℝ)*(V s+9186)+(127+K)/p) := by
  have h1 := strong_cap H hH H le_rfl s
  have h2 := compact_cap_sqrt H s hH
  calc
    _ ≤ D H s+(127+K)*Real.sqrt (H:ℝ)/p := h1
    _ ≤ Real.sqrt (H:ℝ)*(19*(s.1:ℝ)+(17/128:ℝ)*(V s+9186))+(127+K)*Real.sqrt (H:ℝ)/p :=
      add_le_add h2 le_rfl
    _ = _ := by ring

#print axioms successful_trial
#print axioms trial_growth
#print axioms merger_cap_sqrt
end
end CollatzConjecture.SymbolicCompactTrialNow

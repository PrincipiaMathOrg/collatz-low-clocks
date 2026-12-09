import Collatz.Community.Ledger.ActualTrueTroughBridge

/-! Original181-25 semantic integration of the fixed reward/cluster/suffix
certificate. Original chronological, reward and matrix authors retain credit.
Actual181-22/24 inputs stay explicit; no numeric certificate is asserted.
GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181
open Finset HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open scoped Classical

structure RewardRecurrence {ι : Type*} (M : ℕ) (alpha : ι → ℝ)
    (W : ι → ι → ℝ) (A : ℕ → ι → ℝ) : Prop where
  nonneg : ∀ n,n ≤ M → ∀ i,0 ≤ A n i
  matrix_nonneg : ∀ i k,0 ≤ W i k
  step : ∀ n,n < M → ∀ i k,(1-alpha i)+W i k*A n k ≤ A (n+1) i

/-- State-preserving reward induction along any finite path. No selected
state sequence or optimizer alternative is trusted. -/
theorem reward_path_sum {ι : Type*} (M : ℕ) (alpha : ι → ℝ)
    (W : ι → ι → ℝ) (A : ℕ → ι → ℝ) (hc : RewardRecurrence M alpha W A)
    (n : ℕ) (hn : n ≤ M) (x charge : ℕ → ℝ) (state : ℕ → ι)
    (hx : ∀ j,0 ≤ x j)
    (hcharge : ∀ j,j < n → charge j ≤ (1-alpha (state j))*x j)
    (hedge : ∀ j,j+1 < n → x (j+1) ≤ W (state j) (state (j+1))*x j) :
    (∑ j∈range n,charge j) ≤ x 0*A n (state 0) := by
  induction n generalizing x charge state with
  | zero =>
    simpa using mul_nonneg (hx 0) (hc.nonneg 0 (by omega) (state 0))
  | succ n ih =>
    by_cases hn0 : n=0
    · subst n
      have hh := hc.step 0 (by omega) (state 0) (state 0)
      have hp := mul_nonneg (hc.matrix_nonneg (state 0) (state 0))
        (hc.nonneg 0 (by omega) (state 0))
      have ha : 1-alpha (state 0) ≤ A 1 (state 0) := by linarith
      simpa only [Nat.zero_add,sum_range_one] using (hcharge 0 (by omega)).trans
        (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right ha (hx 0))
    · have htail := ih (by omega) (fun j => x (j+1)) (fun j => charge (j+1))
        (fun j => state (j+1)) (fun j => hx (j+1))
        (fun j hj => hcharge (j+1) (by omega))
        (fun j hj => hedge (j+1) (by omega))
      have he := hedge 0 (by omega)
      simp only [Nat.zero_add] at he
      have hA := hc.nonneg n (by omega) (state 1)
      have hr := hc.step n (by omega) (state 0) (state 1)
      calc
        _=charge 0+(∑ j∈range n,charge (j+1)) := by
          rw [sum_range_succ'];ring
        _≤(1-alpha (state 0))*x 0+x 1*A n (state 1) :=
          add_le_add (hcharge 0 (by omega)) htail
        _≤(1-alpha (state 0))*x 0+(W (state 0) (state 1)*x 0)*A n (state 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right he hA)
        _=x 0*((1-alpha (state 0))+W (state 0) (state 1)*A n (state 1)) := by ring
        _≤x 0*A (n+1) (state 0) := mul_le_mul_of_nonneg_left hr (hx 0)

def geometricCost (C mu : ℝ) (n : ℕ) : ℝ :=
  1+C*(∑ j∈range (n-1),mu^(j+1))

theorem unit_padding (M : ℕ) (B : ℕ → ℝ)
    (hstep : ∀ k,1 ≤ k → k+1 ≤ M → B k+1 ≤ B (k+1))
    (r n : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) (hn : n ≤ M) :
    B r+(n-r:ℕ) ≤ B n := by
  induction n, hrn using Nat.le_induction with
  | base => simp
  | succ n hle ih =>
    have hh := hstep n (by omega) hn
    have hs : n+1-r=(n-r)+1 := by omega
    rw [hs]
    push_cast
    linarith [ih (by omega)]

/-- Exactly the two alternatives in each frozen suffix row. A cluster
row is required only when a high initial state is eligible. -/
def SuffixRows (g : ℕ) (R low : ℕ → ℝ) (B : ℕ → ℕ → ℝ) (V : ℕ → ℝ)
    (eligible : ℕ → Prop) : Prop :=
  V (g+1)=0 ∧ ∀ j,1 ≤ j → j ≤ g →
    (R j+V (j+1) ≤ V j) ∨
    ((low j+V (j+1) ≤ V j) ∧ (eligible j → ∀ n,1 ≤ n → j+n ≤ g+1 →
      B j n+(if j+n ≤ g then low (j+n)+V (j+n+1) else 0) ≤ V j))

/-- All actual high/low layouts are covered. The high block length is
chosen from the actual first low separator, never from a producer path. -/
theorem suffix_sum_from_rows (g : ℕ) (charge R low : ℕ → ℝ)
    (B : ℕ → ℕ → ℝ) (V : ℕ → ℝ) (high eligible : ℕ → Prop)
    (hrows : SuffixRows g R low B V eligible)
    (hR : ∀ j,1 ≤ j → j ≤ g → charge j ≤ R j)
    (hlow : ∀ j,1 ≤ j → j ≤ g → ¬high j → charge j ≤ low j)
    (helig : ∀ j,1 ≤ j → j ≤ g → high j → eligible j)
    (hcluster : ∀ j n,1 ≤ j → 1 ≤ n → j+n ≤ g+1 →
      (∀ r,r < n → high (j+r)) → (∑ r∈range n,charge (j+r)) ≤ B j n) :
    (∑ r∈range g,charge (r+1)) ≤ V 1 := by
  classical
  have main : ∀ n,n ≤ g → ∀ j,1 ≤ j → j+n=g+1 →
      (∑ r∈range n,charge (j+r)) ≤ V j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn j hj he
      by_cases hn0 : n=0
      · subst n
        have hj' : j=g+1 := by omega
        rw [hj',hrows.1]
        simp
      have hnpos : 0 < n := by omega
      have hjg : j ≤ g := by omega
      have hsplit : (∑ r∈range n,charge (j+r))=
          charge j+(∑ r∈range (n-1),charge (j+1+r)) := by
        have hs := sum_range_succ' (fun r => charge (j+r)) (n-1)
        rw [show n-1+1=n by omega] at hs
        have hsum : (∑ r∈range (n-1),charge (j+(r+1)))=
            ∑ r∈range (n-1),charge (j+1+r) := by
          apply sum_congr rfl
          intro r _
          congr 1
          omega
        rw [hsum] at hs
        simpa only [Nat.add_zero,add_comm] using hs
      have htail := ih (n-1) (by omega) (by omega) (j+1) (by omega) (by omega)
      rcases hrows.2 j hj hjg with hs | ⟨hl,hc⟩
      · rw [hsplit]
        exact (add_le_add (hR j hj hjg) htail).trans hs
      by_cases hjhigh : high j
      · let bad := (range n).filter (fun r => ¬high (j+r))
        by_cases hbad : bad.Nonempty
        · let k := bad.min' hbad
          have hkmem : k∈bad := min'_mem bad hbad
          obtain ⟨hkn,hkbad⟩ := mem_filter.mp hkmem
          have hkn' : k < n := mem_range.mp hkn
          have hk0 : 1 ≤ k := by
            by_contra! hh
            have he0 : k=0 := by omega
            exact hkbad (by simpa only [he0,Nat.add_zero] using hjhigh)
          have hprefix : ∀ r,r < k → high (j+r) := by
            intro r hr
            by_contra hhr
            have hrmem : r∈bad := mem_filter.mpr ⟨mem_range.mpr (by omega),hhr⟩
            have hkr : k ≤ r := min'_le bad r hrmem
            omega
          have hcl := hcluster j k hj hk0 (by omega) hprefix
          have hsep := hlow (j+k) (by omega) (by omega) hkbad
          have hrest := ih (n-k-1) (by omega) (by omega) (j+k+1) (by omega) (by omega)
          have hcap := hc (helig j hj hjg hjhigh) k hk0 (by omega)
          rw [ite_eq_left (by omega : j+k ≤ g)] at hcap
          have hsplit2 : (∑ r∈range n,charge (j+r))=
              (∑ r∈range k,charge (j+r))+charge (j+k)+
                (∑ r∈range (n-k-1),charge (j+k+1+r)) := by
            have hs := sum_range_add (fun r => charge (j+r)) (k+1) (n-k-1)
            rw [show k+1+(n-k-1)=n by omega,sum_range_succ] at hs
            simpa only [Nat.add_assoc] using hs
          rw [hsplit2]
          linarith
        · have hall : ∀ r,r < n → high (j+r) := by
            intro r hr
            by_contra hh
            exact hbad ⟨r,mem_filter.mpr ⟨mem_range.mpr hr,hh⟩⟩
          have hcl := hcluster j n hj (by omega) (by omega) hall
          have hcap := hc (helig j hj hjg hjhigh) n (by omega) (by omega)
          rw [ite_eq_right (by omega : ¬j+n ≤ g),add_zero] at hcap
          exact hcl.trans hcap
      · rw [hsplit]
        exact (add_le_add (hlow j hj hjg hjhigh) htail).trans hl
  simpa only [Nat.add_comm] using main g le_rfl 1 le_rfl (by omega)

variable (w : List ℕ) [NeZero (heavy w).card]

/-- The original181-22 all-high actual complete-path conclusion, reused
from the retired181-23 local interface. No restart/cluster sum is assumed. -/
def ClusterPathGrowth (s : Fin (heavy w).card) (C mu H : ℝ) : Prop :=
  ∀ r (a : Fin (r+1) → ℕ),
    (∀ i,trough w s (a i)) →
    (∀ i : Fin r,edge w s (a i.castSucc) (a i.succ)) →
    (∀ i,H ≤ height w s (a i)) →
    height w s (a (Fin.last r)) ≤ C*mu^r*height w s (a 0)

/-- Every nontrue position has its EXACT unit cost, for every actual
placement. This joins a true-path cluster bound to the checked padding. -/
theorem actual_padded_cluster (s : Fin (heavy w).card) (j n M : ℕ)
    (hn : 1 ≤ n) (hnM : n ≤ M) (hj : trough w s j) (B : ℕ → ℝ)
    (hstep : ∀ k,1 ≤ k → k+1 ≤ M → B k+1 ≤ B (k+1))
    (htrue : (∑ r∈(range n).filter (fun r => trough w s (j+r)),
      (ActualTrueTrough.rise w s (j+r):ℝ)) ≤
      B ((range n).filter (fun r => trough w s (j+r))).card) :
    (∑ r∈range n,(ActualTrueTrough.rise w s (j+r):ℝ)) ≤ B n := by
  classical
  let T := (range n).filter (fun r => trough w s (j+r))
  let U := (range n).filter (fun r => ¬trough w s (j+r))
  have hcount := card_filter_add_card_filter_not (s:=range n)
    (fun r => trough w s (j+r))
  have hcount' : T.card+U.card=n := by simpa only [card_range] using hcount
  have hpos : 1 ≤ T.card := by
    have hzero : 0∈T := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using hj⟩
    have hh := card_pos.mpr ⟨0,hzero⟩
    omega
  have hunits : (∑ r∈U,(ActualTrueTrough.rise w s (j+r):ℝ))=(U.card:ℝ) := by
    calc
      _=∑ _r∈U,(1:ℝ) := by
        apply sum_congr rfl
        intro r hr
        rw [interior_rise w s (j+r) (mem_filter.mp hr).2]
        norm_num
      _=_ := by simp
  have hs := sum_filter_add_sum_filter_not (range n) (fun r => trough w s (j+r))
    (fun r => (ActualTrueTrough.rise w s (j+r):ℝ))
  change (∑ r∈T,(ActualTrueTrough.rise w s (j+r):ℝ))+
    (∑ r∈U,(ActualTrueTrough.rise w s (j+r):ℝ))=_ at hs
  rw [hunits] at hs
  have hpad := unit_padding M B hstep T.card n hpos (by omega) hnM
  have hu : U.card=n-T.card := by omega
  rw [hu] at hs
  rw [←hs]
  exact (add_le_add htrue (le_refl ((n-T.card:ℕ):ℝ))).trans hpad

theorem clusterPathGrowth_of_higher_threshold (s : Fin (heavy w).card)
    (C mu H0 H1 : ℝ) (hH : H0 ≤ H1) (hg : ClusterPathGrowth w s C mu H0) :
    ClusterPathGrowth w s C mu H1 := by
  intro r a ht he hh
  exact hg r a ht he (fun i => hH.trans (hh i))

/-- Only the actual outputs requested from181-24. No cluster/suffix bound
or producer-selected segmentation is included. -/
structure ClusterChronology (s : Fin (heavy w).card) (ι : Type*) (M : ℕ) (H : ℝ) where
  state : ℕ → ι
  F : ℕ → ι → ℝ
  R : ℕ → ℝ
  alpha : ι → ℝ
  W : ι → ι → ℝ
  clock : ∀ j,j ≤ M → trough w s j → height w s j ≤ F j (state j)
  rise : ∀ j,j ≤ M → (ActualTrueTrough.rise w s j:ℝ) ≤ R j
  reward : ∀ j,j ≤ M → trough w s j →
    (ActualTrueTrough.rise w s j:ℝ) ≤ (1-alpha (state j))*height w s j
  matrix : ∀ b j,edge w s b j → j ≤ M → H ≤ height w s b → H ≤ height w s j →
    height w s j ≤ W (state b) (state j)*height w s b

theorem actual_state_cluster {ι : Type*} (s : Fin (heavy w).card)
    (M : ℕ) (H : ℝ) (d : ClusterChronology w s ι M H)
    (hd : 0 < cycleDenominator w) (A : ℕ → ι → ℝ)
    (hc : RewardRecurrence M d.alpha d.W A)
    (n : ℕ) (hn : n ≤ M) (p : ℕ → ℕ)
    (hb : ∀ j,j < n → p j ≤ M)
    (ht : ∀ j,j < n → trough w s (p j))
    (hh : ∀ j,j < n → H ≤ height w s (p j))
    (he : ∀ j,j+1 < n → edge w s (p j) (p (j+1))) :
    (∑ j∈range n,(ActualTrueTrough.rise w s (p j):ℝ)) ≤
      height w s (p 0)*A n (d.state (p 0)) := by
  apply reward_path_sum M d.alpha d.W A hc n hn
    (fun j => height w s (p j)) (fun j => (ActualTrueTrough.rise w s (p j):ℝ))
    (fun j => d.state (p j))
  · intro j;exact (actualClock_pos w hd _).le
  · intro j hj;exact d.reward _ (hb j hj) (ht j hj)
  · intro j hj
    exact d.matrix _ _ (he j hj) (hb (j+1) hj) (hh j (by omega)) (hh (j+1) hj)

theorem actual_geometric_cluster (s : Fin (heavy w).card)
    (ha : ∀ a∈w,0<a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (C mu H : ℝ) (hg : ClusterPathGrowth w s C mu H)
    (n : ℕ) (hn : 1 ≤ n) (p : ℕ → ℕ)
    (ht : ∀ j,j < n → trough w s (p j))
    (hh : ∀ j,j < n → H ≤ height w s (p j))
    (he : ∀ j,j+1 < n → edge w s (p j) (p (j+1))) :
    (∑ j∈range n,(ActualTrueTrough.rise w s (p j):ℝ)) ≤
      height w s (p 0)*geometricCost C mu n := by
  have hclock (r : ℕ) (hr : r < n) :
      height w s (p r) ≤ C*mu^r*height w s (p 0) := by
    have hp := hg r (fun i => p i.val)
      (fun i => ht i.val (by have hh := i.isLt;omega))
      (fun i => by
        exact he i.val (by have hh := i.isLt;omega))
      (fun i => hh i.val (by have hh := i.isLt;omega))
    exact hp
  have hcharge (j : ℕ) : (ActualTrueTrough.rise w s (p j):ℝ) ≤ height w s (p j) :=
    length_le_clock w ha hd hi _
  have heq : n-1+1=n := by omega
  have hs := sum_range_succ' (fun j => (ActualTrueTrough.rise w s (p j):ℝ)) (n-1)
  rw [heq] at hs
  calc
    _=(ActualTrueTrough.rise w s (p 0):ℝ)+
        ∑ j∈range (n-1),(ActualTrueTrough.rise w s (p (j+1)):ℝ) := by rw [hs];ring
    _≤height w s (p 0)+∑ j∈range (n-1),C*mu^(j+1)*height w s (p 0) := by
      apply add_le_add (hcharge 0)
      apply sum_le_sum
      intro j hj
      exact (hcharge (j+1)).trans (hclock (j+1) (by have hh := mem_range.mp hj;omega))
    _=height w s (p 0)*geometricCost C mu n := by
      rw [←sum_mul,←mul_sum]
      unfold geometricCost
      ring

theorem actual_cluster_bound {ι : Type*} (s : Fin (heavy w).card)
    (ha : ∀ a∈w,0<a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (M : ℕ) (C mu H : ℝ) (hC : 0 ≤ C) (hmu : 0 ≤ mu)
    (hg : ClusterPathGrowth w s C mu H) (d : ClusterChronology w s ι M H)
    (A : ℕ → ι → ℝ) (hc : RewardRecurrence M d.alpha d.W A)
    (n : ℕ) (hn0 : 1 ≤ n) (hn : n ≤ M) (p : ℕ → ℕ)
    (hb : ∀ j,j < n → p j ≤ M)
    (ht : ∀ j,j < n → trough w s (p j))
    (hh : ∀ j,j < n → H ≤ height w s (p j))
    (he : ∀ j,j+1 < n → edge w s (p j) (p (j+1))) (cap : ℝ)
    (hcert : (∀ i,H ≤ d.F (p 0) i → d.F (p 0) i*A n i ≤ cap) ∨
      (∀ i,H ≤ d.F (p 0) i → d.F (p 0) i*geometricCost C mu n ≤ cap)) :
    (∑ j∈range n,(ActualTrueTrough.rise w s (p j):ℝ)) ≤ cap := by
  have hf := d.clock (p 0) (hb 0 (by omega)) (ht 0 (by omega))
  have helig := (hh 0 (by omega)).trans hf
  rcases hcert with hs | hs
  · have hp := actual_state_cluster w s M H d hd A hc n hn p hb ht hh he
    exact hp.trans ((mul_le_mul_of_nonneg_right hf (hc.nonneg n hn _)).trans (hs _ helig))
  · have hp := actual_geometric_cluster w s ha hd hi C mu H hg n hn0 p ht hh he
    have hngeom : 0 ≤ geometricCost C mu n := by
      unfold geometricCost
      positivity
    exact hp.trans ((mul_le_mul_of_nonneg_right hf hngeom).trans (hs _ helig))

def ClusterRows {ι : Type*} (M : ℕ) (C mu H : ℝ) (F : ℕ → ι → ℝ)
    (A : ℕ → ι → ℝ) (B : ℕ → ℕ → ℝ) : Prop :=
  ∀ j n,1 ≤ j → 1 ≤ n → j+n ≤ M+1 →
    (∀ i,H ≤ F j i → F j i*A n i ≤ B j n) ∨
    (∀ i,H ≤ F j i → F j i*geometricCost C mu n ≤ B j n)

/-- The finite suffix inequalities bound EVERY actual episode. Interior
unit rises are valid low separators; missing eligible states cannot hide
a high true trough. No actual cluster/suffix conclusion is an input. -/
theorem actual_suffix_bound {ι : Type*} (s : Fin (heavy w).card)
    (ha : ∀ a∈w,0<a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (M : ℕ) (C mu H : ℝ) (hC : 0 ≤ C) (hmu : 0 ≤ mu) (hH : 1 ≤ H)
    (hg : ClusterPathGrowth w s C mu H) (d : ClusterChronology w s ι M H)
    (A : ℕ → ι → ℝ) (hc : RewardRecurrence M d.alpha d.W A)
    (B : ℕ → ℕ → ℝ) (hB : ClusterRows M C mu H d.F A B)
    (g : ℕ) (hgm : g ≤ M) (V : ℕ → ℝ)
    (hrows : SuffixRows g d.R (fun j => min (d.R j) H) B V (fun j => ∃ i,H ≤ d.F j i))
    (D : ℝ) (hD : V 1 ≤ D) :
    (∑ r∈range g,(ActualTrueTrough.rise w s (r+1):ℝ)) ≤ D := by
  let high : ℕ → Prop := fun j => trough w s j ∧ H ≤ height w s j
  apply LE.le.trans (b:=V 1) ?_ hD
  apply suffix_sum_from_rows g (fun j => (ActualTrueTrough.rise w s j:ℝ))
    d.R (fun j => min (d.R j) H) B V high (fun j => ∃ i,H ≤ d.F j i) hrows
  · intro j _ hj
    exact d.rise j (hj.trans hgm)
  · intro j _ hj hnot
    apply le_min (d.rise j (hj.trans hgm))
    by_cases ht : trough w s j
    · have hh : height w s j < H := lt_of_not_ge (fun hp => hnot ⟨ht,hp⟩)
      exact (length_le_clock w ha hd hi _).trans hh.le
    · rw [interior_rise w s j ht]
      exact hH
  · intro j _ hj hh
    exact ⟨d.state j,hh.2.trans (d.clock j (hj.trans hgm) hh.1)⟩
  · intro j n hj hn hjn hall
    have hnM : n ≤ M := by omega
    have hb : ∀ r,r < n → j+r ≤ M := by intro r hr;omega
    have ht : ∀ r,r < n → trough w s (j+r) := fun r hr => (hall r hr).1
    have hh : ∀ r,r < n → H ≤ height w s (j+r) := fun r hr => (hall r hr).2
    have he : ∀ r,r+1 < n → edge w s (j+r) (j+(r+1)) := by
      intro r hr
      refine ⟨by omega,ht r (by omega),ht (r+1) hr,?_⟩
      intro k hk hk'
      omega
    have hcert := hB j n hj hn (by omega)
    apply actual_cluster_bound w s ha hd hi M C mu H hC hmu hg d A hc n hn hnM
      (fun r => j+r) hb ht hh he (B j n)
    simpa only [Nat.add_zero] using hcert

/-- Exact fixed181 suffix conclusion. Growth uses5e8; the original
cluster threshold/low cap is5e10, so every retained matrix is applicable.
All literal finite inequalities remain the explicit181-27 check inputs. -/
theorem clusterSuffixBounds {ι : Type*} (s : Fin (heavy w).card)
    (ha : ∀ a∈w,0<a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hg : ClusterPathGrowth w s (23313/20000) (140117/100000) 500000000)
    (d : ClusterChronology w s ι 180 50000000000)
    (A : ℕ → ι → ℝ) (hc : RewardRecurrence 180 d.alpha d.W A)
    (B : ℕ → ℕ → ℝ)
    (hB : ClusterRows 180 (23313/20000) (140117/100000) 50000000000 d.F A B)
    (g : ℕ) (hgm : g ≤ 180) (V : ℕ → ℝ)
    (hrows : SuffixRows g d.R (fun j => min (d.R j) 50000000000) B V
      (fun j => ∃ i,(50000000000:ℝ) ≤ d.F j i)) (D : ℝ) (hD : V 1 ≤ D) :
    (∑ r∈range g,(ActualTrueTrough.rise w s (r+1):ℝ)) ≤ D := by
  have hg' := clusterPathGrowth_of_higher_threshold w s _ _ _ (50000000000:ℝ)
    (by norm_num) hg
  exact actual_suffix_bound w s ha hd hi 180 _ _ _ (by norm_num) (by norm_num)
    (by norm_num) hg' d A hc B hB g hgm V hrows D hD

#print axioms reward_path_sum
#print axioms unit_padding
#print axioms actual_padded_cluster
#print axioms suffix_sum_from_rows
#print axioms actual_state_cluster
#print axioms actual_geometric_cluster
#print axioms actual_cluster_bound
#print axioms actual_suffix_bound
#print axioms clusterSuffixBounds
end
end CollatzConjecture.Minima181

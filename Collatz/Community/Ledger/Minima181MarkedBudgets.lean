import Collatz.Community.Ledger.ActualTrueTroughBridge
import Collatz.Community.Ledger.Native113Scalar
import Collatz.Community.Ledger.MarkedPopulationBounds

/-! Requested181-26 integration. Known last-marker/convolution mathematics,
from the original Cap169/Native113 authors, extended to finite domains and
actual rise charges with actual clock markers. No new analytic/table input
is asserted. Actual-cycle/181 suffix inputs remain explicit. GPT-6.1-Sol. -/
/- Publication repair of C7's original complete proof (findings n-a8678395d3,
SHA256 20da0d758d52ebe5bd1180638a6b0b4cc2a3cb4cd6ae6abba5c0a5e46b166dac).
The changes below use definitional conversion instead of simplifying the
imported height definition, avoiding generation of another module's lazy
equation/congruence declarations. All statements and assumptions are unchanged. -/
namespace CollatzConjecture.Minima181
open Finset HeavyCyclic HercherFloor HercherThreeRise ThreeRiseArithmetic Cap169Marked
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

/-- Exactly the bounded scalar properties checked by181-25/27. -/
structure FiniteCost (M : ℕ) (C : ℕ → ℝ) : Prop where
  zero : C 0=0
  nonneg : ∀ n,n≤M → 0≤C n
  superadd : ∀ a b,a+b≤M → C a+C b≤C (a+b)

private theorem cost_mono {M : ℕ} {C : ℕ → ℝ} (h : FiniteCost M C)
    {a b : ℕ} (hab : a≤b) (hb : b≤M) : C a≤C b := by
  have hh := h.superadd a (b-a) (by omega)
  have he : a+(b-a)=b := by omega
  rw [he] at hh
  have hn := h.nonneg (b-a) (by omega)
  linarith

/- The established Native113MarkedBounded last-low proof, with two necessary
domain changes: marks concern X, charges concern A; no170-sized array or
169 ceiling. The original highCount combinatorics are imported unchanged. -/
private theorem marked_prefix (M m : ℕ) (hm : m≤M)
    (X A : ℕ → ℝ) (B : ℝ) (hB : 0≤B) (C : ℕ → ℝ)
    (hc : FiniteCost M C)
    (hmark : ∀ (t : ℕ), t < m → X t ≤ B → A t ≤ B)
    (hsuffix : ∀ (t : ℕ), t < m → X t ≤ B → ∀ (a : ℕ), t+a < m →
      (∑ j∈range a,A (t+1+j))≤C a)
    (h0 : X 0≤B) :
    ∀ n,n≤ m → (∑ j∈range n,A j)≤(n:ℝ)*B+C (highCount X B n) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn0 : n=0
    · subst n
      simp [highCount,hc.zero]
    let lows := (range n).filter (fun j => X j≤B)
    have hmem0 : 0∈lows := mem_filter.mpr ⟨mem_range.mpr (by omega),h0⟩
    have hlows : lows.Nonempty := ⟨0,hmem0⟩
    let b := lows.max' hlows
    have hbmem := max'_mem lows hlows
    have hb : b<n := mem_range.mp (mem_filter.mp hbmem).1
    have hbX : X b≤B := (mem_filter.mp hbmem).2
    by_cases he : b+1=n
    · have hh := ih b hb (by omega)
      have hbA := hmark b (by omega) hbX
      rw [←he,sum_range_succ,highCount_succ X B b hbX]
      push_cast
      nlinarith
    · let a := n-(b+1)
      have ha : 0<a := by dsimp [a];omega
      have hsum : b+1+a=n := by dsimp [a];omega
      have hprefix := ih (b+1) (by omega) (by omega)
      have hhigh : ∀ j,b+1≤j → j<b+1+a → B<X j := by
        intro j hj hjn
        by_contra! hh
        have hm' : j∈lows := mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩
        have hjb : j≤b := le_max' lows j hm'
        omega
      have hcounts : highCount X B n=highCount X B (b+1)+a := by
        rw [←hsum]
        exact highCount_tail X B (b+1) a hhigh
      have hca := hc.superadd (highCount X B (b+1)) a
        (by rw [←hcounts];exact (highCount_le X B n).trans (by omega))
      rw [←hcounts] at hca
      have htail := hsuffix b (by omega) hbX a (by omega)
      have hnb : ((b+1:ℕ):ℝ)*B≤(n:ℝ)*B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show b+1≤n by omega)) hB
      rw [←hsum,sum_range_add]
      have htail' : (∑ j∈range a,A (b+1+j))≤C a := htail
      rw [hsum]
      linarith

variable (w : List ℕ) [NeZero (heavy w).card]

/-- The all-start suffix conclusion supplied by181-24/25. It contains no
partition/spacing/independence hypothesis, nor a claimed population budget. -/
def SuffixCosts (B : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ s : Fin (heavy w).card,ActualTrueTrough.height w s 0≤B →
    ∀ g,g<(heavy w).card →
      (∑ j∈range g,(ActualTrueTrough.rise w s (j+1):ℝ))≤C g

def clockMarks (B : ℝ) : Finset (Fin (heavy w).card) :=
  univ.filter (fun i => actualClock w i≤B)

def smallMarks (B : ℕ) : Finset (Fin (heavy w).card) :=
  univ.filter (fun i => endpoint w i<2^B)

omit [NeZero (heavy w).card] in
theorem smallMarks_subset_clockMarks (B : ℕ) :
    smallMarks w B⊆clockMarks w (B:ℝ) := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,clock_le_nat w i
    (by have hh := (mem_filter.mp hi).2;omega)⟩

theorem clock_count_reindex (B : ℝ) (s : Fin (heavy w).card) :
    ((range (heavy w).card).filter
      (fun j => ActualTrueTrough.height w s j≤B)).card=(clockMarks w B).card := by
  classical
  have hh := cyclic_sum_split
    (fun i : Fin (heavy w).card => if actualClock w i≤B then (1:ℝ) else 0)
    s (H:=(heavy w).card) le_rfl
  simp only [Nat.sub_self,range_zero,sum_empty,add_zero] at hh
  have hn : (∑ i : Fin (heavy w).card,if actualClock w i≤B then (1:ℕ) else 0)=
      ∑ j∈range (heavy w).card,
        if actualClock w (ActualTrueTrough.phase w s j)≤B then (1:ℕ) else 0 := by
    exact_mod_cast hh
  change ((range (heavy w).card).filter
    (fun j => actualClock w (ActualTrueTrough.phase w s j)≤B)).card=
      (clockMarks w B).card
  simpa [sum_boole,clockMarks] using hn.symm

theorem high_count_complement (B : ℝ) (s : Fin (heavy w).card) :
    (clockMarks w B).card+highCount (ActualTrueTrough.height w s) B (heavy w).card=
      (heavy w).card := by
  classical
  rw [←clock_count_reindex w B s]
  change ((range (heavy w).card).filter
      (fun j => actualClock w (ActualTrueTrough.phase w s j)≤B)).card+
    highCount (fun j => actualClock w (ActualTrueTrough.phase w s j)) B (heavy w).card=
      (heavy w).card
  have hh := card_filter_add_card_filter_not (s:=range (heavy w).card)
    (fun j => actualClock w (ActualTrueTrough.phase w s j)≤B)
  simpa [not_le,highCount,sum_boole] using hh

theorem actual_marked_sum (M : ℕ) (hm : (heavy w).card≤M)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (B : ℝ) (hB : 0≤B) (C : ℕ → ℝ) (hc : FiniteCost M C)
    (hcost : SuffixCosts w B C) (s : Fin (heavy w).card)
    (hstart : ActualTrueTrough.height w s 0≤B) :
    (w.length:ℝ)≤((heavy w).card:ℝ)*B+
      C (highCount (ActualTrueTrough.height w s) B (heavy w).card) := by
  rw [←ActualTrueTrough.total_rises w s]
  apply marked_prefix M (heavy w).card hm
    (ActualTrueTrough.height w s) (fun j => (ActualTrueTrough.rise w s j:ℝ))
    B hB C hc
  · intro t _ ht
    have hh := length_le_clock w ha hd hi (ActualTrueTrough.phase w s t)
    have hh' : (ActualTrueTrough.rise w s t:ℝ)≤ActualTrueTrough.height w s t := by
      exact hh
    exact hh'.trans ht
  · intro t _ ht a hta
    have ht' : ActualTrueTrough.height w (ActualTrueTrough.phase w s t) 0≤B := by
      change actualClock w (ActualTrueTrough.phase w s t+0)≤B
      rw [add_zero]
      exact ht
    have hh := hcost (ActualTrueTrough.phase w s t) ht' a (by omega)
    simpa only [ActualTrueTrough.rise,ActualTrueTrough.phase,Nat.cast_add,Nat.cast_one,
      add_assoc,add_left_comm,add_comm] using hh
  · exact hstart
  · exact le_rfl

/-- Nonempty marks may be placed anywhere, including interior unit rises.
The leading term is M*B; no marker arrangement is supplied as a hypothesis. -/
theorem marked_budget_of_mark (M : ℕ) (hm : (heavy w).card≤M)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (B : ℕ) (C : ℕ → ℝ) (hc : FiniteCost M C)
    (hcost : SuffixCosts w (B:ℝ) C) (forced : ℕ)
    (hmarks : (smallMarks w B).Nonempty) (hforced : forced≤(smallMarks w B).card) :
    w.length≤M*B+⌈C (M-forced)⌉₊ := by
  have hsubset := smallMarks_subset_clockMarks w B
  obtain ⟨s,hs⟩ := hmarks
  have hsclock : s∈clockMarks w (B:ℝ) := hsubset hs
  have hstart : ActualTrueTrough.height w s 0≤(B:ℝ) := by
    change actualClock w (s+0)≤(B:ℝ)
    rw [add_zero]
    exact (mem_filter.mp hsclock).2
  have hh := actual_marked_sum w M hm ha hd hi B (by positivity) C hc hcost s hstart
  have hcounts := high_count_complement w (B:ℝ) s
  have hcount : forced≤(clockMarks w (B:ℝ)).card :=
    hforced.trans (card_le_card hsubset)
  have hhigh : highCount (ActualTrueTrough.height w s) (B:ℝ) (heavy w).card≤M-forced := by omega
  have hmono := cost_mono hc hhigh (by omega)
  have hceil : C (M-forced)≤(⌈C (M-forced)⌉₊:ℝ) := Nat.le_ceil _
  have hbase : ((heavy w).card:ℝ)*(B:ℝ)≤(M:ℝ)*(B:ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  have ht : (w.length:ℝ)≤(M:ℝ)*(B:ℝ)+(⌈C (M-forced)⌉₊:ℝ) :=
    hh.trans (add_le_add hbase (hmono.trans hceil))
  exact_mod_cast ht

/-- A positive forced population supplies the starting mark automatically. -/
theorem marked_budget (M : ℕ) (hm : (heavy w).card≤M)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (B : ℕ) (C : ℕ → ℝ) (hc : FiniteCost M C)
    (hcost : SuffixCosts w (B:ℝ) C) (forced : ℕ) (hpos : 0<forced)
    (hforced : forced≤(smallMarks w B).card) :
    w.length≤M*B+⌈C (M-forced)⌉₊ := by
  exact marked_budget_of_mark w M hm ha hd hi B C hc hcost forced
    (card_pos.mp (by omega)) hforced

private theorem sum_split_first_last (A : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m) :
    (∑ j∈range m,A j)=A 0+(∑ j∈range (m-2),A (j+1))+A (m-1) := by
  have h1 : m-1+1=m := by omega
  have h2 : m-2+1=m-1 := by omega
  have hs := sum_range_succ A (m-1)
  rw [h1] at hs
  have ht := sum_range_succ' A (m-2)
  rw [h2] at ht
  rw [hs,ht]
  ring

/-- The first rise and last incoming rise are charged once each. F71's
already established93-minimum exclusion handles the degenerate cases. -/
theorem global_budget (M : ℕ) (hm : (heavy w).card≤M)
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (R : ℕ) (C : ℕ → ℝ) (hc : FiniteCost M C)
    (hcost : SuffixCosts w (R:ℝ) C) (s : Fin (heavy w).card)
    (hroot : ActualTrueTrough.height w s 0≤(R:ℝ))
    (hincoming : ActualTrueTrough.rise w s ((heavy w).card-1)≤72*R*(129+5)^2) :
    w.length≤R+⌈C (M-2)⌉₊+72*R*(129+5)^2 := by
  have h93 := ninety_three_at_barina verified w ha hd hi hne
  have hm2 : 2≤(heavy w).card := by
    have hh : 93≤(heavy w).card := by simpa only [card_heavy] using h93
    omega
  have hfirst : (ActualTrueTrough.rise w s 0:ℝ)≤(R:ℝ) := by
    have hh := length_le_clock w ha hd hi (ActualTrueTrough.phase w s 0)
    have hh' : (ActualTrueTrough.rise w s 0:ℝ)≤ActualTrueTrough.height w s 0 := by
      exact hh
    exact hh'.trans hroot
  have hmiddle := hcost s hroot ((heavy w).card-2) (by omega)
  have hmono := cost_mono hc (show (heavy w).card-2≤M-2 by omega) (by omega)
  have hceil : C (M-2)≤(⌈C (M-2)⌉₊:ℝ) := Nat.le_ceil _
  have hlast : (ActualTrueTrough.rise w s ((heavy w).card-1):ℝ)≤
      (72*R*(129+5)^2:ℕ) := by exact_mod_cast hincoming
  have hsum := sum_split_first_last (fun j => (ActualTrueTrough.rise w s j:ℝ))
    (heavy w).card hm2
  rw [ActualTrueTrough.total_rises w s] at hsum
  have ht : (w.length:ℝ)≤(R:ℝ)+(⌈C (M-2)⌉₊:ℝ)+(72*R*(129+5)^2:ℕ) := by
    linarith only [hfirst,hmiddle,hmono,hceil,hlast,hsum]
  exact_mod_cast ht

/-- Reuse the established mass-to-population lemma; no new reciprocal-gap
or independence hypothesis is introduced by the marked-budget consumer. -/
theorem budget_of_mass (M : ℕ) (hm : (heavy w).card≤M)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (B : ℕ) (C : ℕ → ℝ) (hc : FiniteCost M C)
    (hcost : SuffixCosts w (B:ℝ) C) (forced : ℕ) (hpos : 0<forced)
    (q L : ℝ) (hq0 : 0≤q) (hq1 : q≤1)
    (hmass : L<((smallMarks w B).card:ℝ)+
      (((heavy w).card-(smallMarks w B).card:ℕ):ℝ)*q)
    (hreverse : (forced:ℝ)-1+((M:ℝ)-(forced:ℝ)+1)*q≤L) :
    w.length≤M*B+⌈C (M-forced)⌉₊ := by
  have hcounts := high_count_complement w (B:ℝ) (0:Fin (heavy w).card)
  have hsubset := smallMarks_subset_clockMarks w B
  have hcard := card_le_card hsubset
  have hs : (smallMarks w B).card≤(heavy w).card := by omega
  have hf := MarkedPopulation.force_marks (heavy w).card (smallMarks w B).card
    forced M q L hs hm hq0 hq1 hmass hreverse
  exact marked_budget w M hm ha hd hi B C hc hcost forced hpos hf

/-- Both exact181-26 budget implications, with their named suffix and BL
dependency outputs exposed. No181 count or underlying analytic input is asserted. -/
theorem markedBudgets
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hm : (heavy w).card≤180)
    (R : ℕ) (CR : ℕ → ℝ) (hCR : FiniteCost 180 CR)
    (hsuffixR : SuffixCosts w (R:ℝ) CR) (s : Fin (heavy w).card)
    (hroot : ActualTrueTrough.height w s 0≤(R:ℝ))
    (hincoming : ActualTrueTrough.rise w s ((heavy w).card-1)≤72*R*(129+5)^2) :
    (∀ (B : ℕ) (CB : ℕ → ℝ),FiniteCost 180 CB → SuffixCosts w (B:ℝ) CB →
      ∀ forced,0<forced → forced≤(smallMarks w B).card →
        w.length≤180*B+⌈CB (180-forced)⌉₊) ∧
      w.length≤R+⌈CR 178⌉₊+72*R*(129+5)^2 := by
  constructor
  · intro B CB hCB hsuffixB forced hpos hforced
    exact marked_budget w 180 hm ha hd hi B CB hCB hsuffixB forced hpos hforced
  · exact global_budget w 180 hm verified ha hd hi hne R CR hCR hsuffixR s hroot hincoming

#print axioms marked_budget
#print axioms global_budget
#print axioms budget_of_mass
#print axioms markedBudgets
end
end CollatzConjecture.Minima181

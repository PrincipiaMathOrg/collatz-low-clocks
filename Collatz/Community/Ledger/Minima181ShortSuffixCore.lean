import Collatz.Community.Ledger.Minima181ClusterSuffixBounds

/-! Bounded-tail evaluation for arbitrary finite charge certificates.
The original 181 suffix/cluster argument and its authors retain credit.
The evaluator is not trusted: the ordinary kernel checks every resulting
suffix alternative and budget. A second alternative is admitted only on
at most K final positions; hence only clusters of length at most K are
required. This does not assert any physical estimate. GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181ShortSuffixCore
open Finset
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option Elab.async false

def value (a : Array ℕ) (j : ℕ) : ℕ := a[j]?.getD 0

def cluster (B : Array (Array ℕ)) (j n : ℕ) : ℕ := value (B[j]?.getD #[]) n

def active (B : Array (Array ℕ)) (j : ℕ) : Bool := decide (0 < (B[j]?.getD #[]).size)

def low (H : ℕ) (R : Array ℕ) (j : ℕ) : ℕ := min (value R j) H

/-- Backward dynamic programming. Only the last K positions may select
cluster alternatives; earlier positions use their individual charge caps. -/
def evaluate (K H : ℕ) (R : Array ℕ) (B : Array (Array ℕ)) (g : ℕ) : Array ℕ :=
  (List.range (min g K)).foldr (fun i V =>
    let j := g-min g K+i+1
    let simple := value R j+value V (j+1)
    let separate := low H R j+value V (j+1)
    let block := if active B j then
      ((List.range (g+1-j)).map (fun r =>
        let n := r+1
        cluster B j n+(if j+n ≤ g then low H R (j+n)+value V (j+n+1) else 0))).foldl max separate
      else separate
    V.set! j (if g+1-j ≤ K then min simple block else simple)) (Array.replicate (g+2) 0)

def rowCheck (K H : ℕ) (R : Array ℕ) (B : Array (Array ℕ))
    (g : ℕ) (V : Array ℕ) (j : ℕ) : Bool :=
  decide (value R j+value V (j+1) ≤ value V j) ||
    (decide (low H R j+value V (j+1) ≤ value V j ∧ g+1-j ≤ K) &&
      (!active B j || (List.range (g+1-j)).all (fun r =>
        decide (cluster B j (r+1)+
          (if j+(r+1) ≤ g then low H R (j+(r+1))+value V (j+(r+1)+1) else 0) ≤ value V j))))

def prefixCheck (M : ℕ) (R P : Array ℕ) : Bool :=
  (List.range M).all (fun j => decide (value P j+value R (j+1) ≤ value P (j+1)))

def caseCheck (K H : ℕ) (R P : Array ℕ) (B : Array (Array ℕ)) (C : Array ℕ) (g : ℕ) : Bool :=
  let len := min g K
  let start := g-len
  let V := evaluate K H R B g
  decide (value V (g+1)=0 ∧
    value P start+value V (start+1) ≤ value C g) &&
    (List.range len).all (fun i => rowCheck K H R B g V (start+i+1))

def valid (M K H : ℕ) (R P : Array ℕ) (B : Array (Array ℕ)) (C : Array ℕ) : Bool :=
  prefixCheck M R P && (List.range (M+1)).all (caseCheck K H R P B C)

def chunkCheck (M width K H : ℕ) (R P : Array ℕ) (B : Array (Array ℕ))
    (C : Array ℕ) (k : ℕ) : Bool :=
  (List.range width).all (fun i =>
    if k*width+i ≤ M then caseCheck K H R P B C (k*width+i) else true)

/-- Bounded checking batches preserve the same complete finite statement. -/
theorem valid_of_chunks (M width K H : ℕ) (hwidth : 0 < width)
    (R P : Array ℕ) (B : Array (Array ℕ)) (C : Array ℕ)
    (hp : prefixCheck M R P=true)
    (h : ∀ k,k ≤ M/width → chunkCheck M width K H R P B C k=true) :
    valid M K H R P B C=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hp,?_⟩
  apply List.all_eq_true.mpr
  intro g hg
  have hgm : g ≤ M := by have := List.mem_range.mp hg;omega
  have hk : g/width ≤ M/width := Nat.div_le_div_right hgm
  have hi : g%width ∈ List.range width := List.mem_range.mpr (Nat.mod_lt g hwidth)
  have hh := List.all_eq_true.mp (h (g/width) hk) (g%width) hi
  have he : g/width*width+g%width=g := by simpa only [Nat.mul_comm] using Nat.div_add_mod g width
  simpa only [he,ite_eq_left hgm] using hh

/-- Every checked alternative has its literal mathematical meaning. -/
theorem row_of_checked (K H : ℕ) (R : Array ℕ) (B : Array (Array ℕ))
    (g : ℕ) (V : Array ℕ) (j : ℕ) (hj : 1 ≤ j) (hjg : j ≤ g)
    (h : rowCheck K H R B g V j=true) :
    (value R j+value V (j+1) ≤ value V j) ∨
    (low H R j+value V (j+1) ≤ value V j ∧ g+1-j ≤ K ∧
      (active B j=true → ∀ n,1 ≤ n → j+n ≤ g+1 →
        cluster B j n+(if j+n ≤ g then low H R (j+n)+value V (j+n+1) else 0) ≤ value V j)) := by
  unfold rowCheck at h
  rcases Bool.or_eq_true_iff.mp h with hs | hb
  · exact Or.inl (of_decide_eq_true hs)
  · have hh := Bool.and_eq_true_iff.mp hb
    have hlow := of_decide_eq_true hh.1
    refine Or.inr ⟨hlow.1,hlow.2,?_⟩
    intro hact n hn hng
    have hall : (List.range (g+1-j)).all (fun r =>
        decide (cluster B j (r+1)+
          (if j+(r+1) ≤ g then low H R (j+(r+1))+value V (j+(r+1)+1) else 0) ≤ value V j))=true := by
      simpa only [hact,Bool.not_true,Bool.false_or] using hh.2
    have hm : n-1 ∈ List.range (g+1-j) := List.mem_range.mpr (by omega)
    have hn1 : n-1+1=n := by omega
    have ht := of_decide_eq_true (List.all_eq_true.mp hall (n-1) hm)
    simpa only [hn1] using ht

/-- Sound for every charge/high pattern. Long blocks need no analytic
input: they are bounded by the sum of individual caps. Short blocks are
exactly the remaining explicit mathematical input. -/
theorem sum_bound_of_checked (M K H : ℕ) (R P : Array ℕ)
    (B : Array (Array ℕ)) (C : Array ℕ) (h : valid M K H R P B C=true)
    (g : ℕ) (hg : g ≤ M) (charge : ℕ → ℝ) (high : ℕ → Prop)
    (hR : ∀ j,1 ≤ j → j ≤ g → charge j ≤ (value R j:ℝ))
    (hlow : ∀ j,1 ≤ j → j ≤ g → ¬high j → charge j ≤ (low H R j:ℝ))
    (helig : ∀ j,1 ≤ j → j ≤ g → high j → active B j=true)
    (hshort : ∀ j n,1 ≤ j → 1 ≤ n → j+n ≤ g+1 → n ≤ K →
      (∀ r,r < n → high (j+r)) → (∑ r ∈ range n,charge (j+r)) ≤ (cluster B j n:ℝ)) :
    (∑ r ∈ range g,charge (r+1)) ≤ (value C g:ℝ) := by
  let len := min g K
  let start := g-len
  let V := evaluate K H R B g
  have hlen : len ≤ g := min_le_left _ _
  have hlenK : len ≤ K := min_le_right _ _
  have hsum : start+len=g := by dsimp [start];omega
  have hmain := Bool.and_eq_true_iff.mp h
  have hv := List.all_eq_true.mp hmain.2 g (List.mem_range.mpr (by omega))
  change (decide (value V (g+1)=0 ∧
    value P start+value V (start+1) ≤ value C g) &&
    (List.range len).all (fun i => rowCheck K H R B g V (start+i+1)))=true at hv
  have hv' := Bool.and_eq_true_iff.mp hv
  have hend := of_decide_eq_true hv'.1
  have hrows : Minima181.SuffixRows len (fun j => (value R (start+j):ℝ))
      (fun j => (low H R (start+j):ℝ)) (fun j n => (cluster B (start+j) n:ℝ))
      (fun j => (value V (start+j):ℝ)) (fun j => active B (start+j)=true) := by
    constructor
    · change (value V (start+(len+1)):ℝ)=0
      rw [show start+(len+1)=g+1 by omega]
      exact_mod_cast hend.1
    · intro j hj hjlen
      have hm : j-1 ∈ List.range len := List.mem_range.mpr (by omega)
      have hs := List.all_eq_true.mp hv'.2 (j-1) hm
      have he : start+(j-1)+1=start+j := by omega
      rw [he] at hs
      rcases row_of_checked K H R B g V (start+j) (by omega) (by omega) hs with hs | ⟨hl,_,hc⟩
      · left
        change (value R (start+j):ℝ)+(value V (start+(j+1)):ℝ) ≤ (value V (start+j):ℝ)
        rw [show start+(j+1)=start+j+1 by omega]
        exact_mod_cast hs
      · right
        constructor
        · change (low H R (start+j):ℝ)+(value V (start+(j+1)):ℝ) ≤ (value V (start+j):ℝ)
          rw [show start+(j+1)=start+j+1 by omega]
          exact_mod_cast hl
        · intro he n hn hng
          have hh := hc he n hn (by omega)
          have ha : start+(j+n)=start+j+n := by omega
          have hb : start+(j+n+1)=start+j+n+1 := by omega
          by_cases hng' : j+n ≤ len
          · rw [ite_eq_left (show start+j+n ≤ g by omega)] at hh
            rw [ite_eq_left hng']
            dsimp only
            rw [ha,hb]
            exact_mod_cast hh
          · rw [ite_eq_right (show ¬start+j+n ≤ g by omega)] at hh
            rw [ite_eq_right hng']
            dsimp only
            exact_mod_cast hh
  have htail := Minima181.suffix_sum_from_rows len (fun j => charge (start+j))
    (fun j => (value R (start+j):ℝ)) (fun j => (low H R (start+j):ℝ))
    (fun j n => (cluster B (start+j) n:ℝ)) (fun j => (value V (start+j):ℝ))
    (fun j => high (start+j)) (fun j => active B (start+j)=true) hrows
    (fun j hj hjlen => hR _ (by omega) (by omega))
    (fun j hj hjlen hh => hlow _ (by omega) (by omega) hh)
    (fun j hj hjlen hh => helig _ (by omega) (by omega) hh)
    (by
      intro j n hj hn hng hh
      have hb : n ≤ K := by omega
      have ht := hshort (start+j) n (by omega) hn (by omega) hb
        (by intro r hr;simpa only [Nat.add_assoc] using hh r hr)
      simpa only [Nat.add_assoc] using ht)
  have hpref : (∑ r ∈ range start,charge (r+1)) ≤
      ∑ r ∈ range start,(value R (r+1):ℝ) := by
    apply sum_le_sum
    intro r hr
    have hr' := mem_range.mp hr
    exact hR _ (by omega) (by omega)
  have hprefix : ∀ n,n ≤ M → (∑ r ∈ range n,value R (r+1)) ≤ value P n := by
    intro n
    induction n with
    | zero => intro _;simp only [range_zero,sum_empty];exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hm : n ∈ List.range M := List.mem_range.mpr (by omega)
      have hs := of_decide_eq_true (List.all_eq_true.mp hmain.1 n hm)
      rw [sum_range_succ]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans hs
  have hpcast : (∑ r ∈ range start,(value R (r+1):ℝ)) ≤ (value P start:ℝ) := by
    exact_mod_cast hprefix start (by omega)
  have hbudget : (∑ r ∈ range start,(value R (r+1):ℝ))+(value V (start+1):ℝ) ≤
      (value C g:ℝ) := by
    have hh : (value P start:ℝ)+(value V (start+1):ℝ) ≤ (value C g:ℝ) := by
      exact_mod_cast hend.2
    exact (add_le_add hpcast (le_refl (value V (start+1):ℝ))).trans hh
  have hs := sum_range_add (fun r => charge (r+1)) start len
  rw [hsum] at hs
  rw [hs]
  have htail' : (∑ r ∈ range len,charge (start+r+1)) ≤ (value V (start+1):ℝ) := by
    simpa only [Nat.add_assoc] using htail
  exact (add_le_add hpref htail').trans hbudget

/-- Fixed-point version, with the scale kept arbitrary and positive. -/
theorem scaled_sum_bound (U M K H : ℕ) (hU : 0 < U) (R P : Array ℕ)
    (B : Array (Array ℕ)) (C : Array ℕ) (h : valid M K H R P B C=true)
    (g : ℕ) (hg : g ≤ M) (charge : ℕ → ℝ) (high : ℕ → Prop)
    (hR : ∀ j,1 ≤ j → j ≤ g → charge j ≤ (value R j:ℝ)/U)
    (hlow : ∀ j,1 ≤ j → j ≤ g → ¬high j → charge j ≤ (low H R j:ℝ)/U)
    (helig : ∀ j,1 ≤ j → j ≤ g → high j → active B j=true)
    (hshort : ∀ j n,1 ≤ j → 1 ≤ n → j+n ≤ g+1 → n ≤ K →
      (∀ r,r < n → high (j+r)) → (∑ r ∈ range n,charge (j+r)) ≤ (cluster B j n:ℝ)/U) :
    (∑ r ∈ range g,charge (r+1)) ≤ (value C g:ℝ)/U := by
  have hUr : (0:ℝ) < U := by exact_mod_cast hU
  apply (le_div_iff₀ hUr).2
  rw [sum_mul]
  apply sum_bound_of_checked M K H R P B C h g hg (fun j => charge j*U) high
  · intro j hj hjg
    exact (le_div_iff₀ hUr).mp (hR j hj hjg)
  · intro j hj hjg hh
    exact (le_div_iff₀ hUr).mp (hlow j hj hjg hh)
  · exact helig
  · intro j n hj hn hng hnK hh
    rw [←sum_mul]
    exact (le_div_iff₀ hUr).mp (hshort j n hj hn hng hnK hh)

#print axioms valid_of_chunks
#print axioms row_of_checked
#print axioms sum_bound_of_checked
#print axioms scaled_sum_bound
end CollatzConjecture.Minima181ShortSuffixCore

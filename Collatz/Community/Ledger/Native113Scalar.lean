import Collatz.Community.Ledger.HercherVerifiedFloor
import Collatz.Community.Ledger.Cap169ProfileCore

/-! Native113 integration bundle, GPT-6.1-Sol.
Original C4/row/physical/profile/marked/lattice authors retain all credit.
Only imports and outer section/module boundaries are reorganized; each
original declaration/proof body is retained unchanged and separately hashed.
This changes no mathematical hypothesis, definition, finite data or checker.
Final canonical server checks, not this source generation, establish validity.
-/

set_option Elab.async false

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Cap169Lattice
section
/- Local replay adaptation: import-only; original source SHA256 55f1d45608a8e42d9b97ef5b63ad028f239302552ba36bc43d475e4d8c8d3104.
 All mathematical declarations and proof bodies are preserved. No canonical replacement claim. -/

/-!
Unimodular one-sided logarithmic gaps for the candidate170 consumer.
Existing Logs23 certified enclosures are rounded to90decimal places;
all five brackets and their determinant signs are checked in Lean.
The original continued-fraction/fixed-bracket/log-enclosure authors
retain their mathematics and proofs. GPT-6.1-Sol.
-/
namespace CollatzConjecture.Cap169Lattice
open HercherFloor
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000
noncomputable section
def log2lo : ℚ := 693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326/10^90
def log2hi : ℚ := 693147180559945309417232121458176568075500134360255254120680009493393621969694715605863327/10^90
def log3lo : ℚ := 1098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754/10^90
def log3hi : ℚ := 1098612288668109691395245236922525704647490557822749451734694333637494293218608966873615755/10^90

theorem round2lo : log2lo ≤ Logs23.L2lo := by decide +kernel
theorem round2hi : Logs23.L2hi ≤ log2hi := by decide +kernel
theorem round3lo : log3lo ≤ Logs23.L2lo+Logs23.L32lo := by decide +kernel
theorem round3hi : Logs23.L2hi+Logs23.L32hi ≤ log3hi := by decide +kernel

theorem log2_bounds : (log2lo:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (log2hi:ℝ) :=
  ⟨(Rat.cast_le.mpr round2lo).trans Logs23.log_two_bounds.1,
   Logs23.log_two_bounds.2.trans (Rat.cast_le.mpr round2hi)⟩
theorem log3_bounds : (log3lo:ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (log3hi:ℝ) :=
  ⟨(Rat.cast_le.mpr round3lo).trans Logs23.log_three_bounds.1,
   Logs23.log_three_bounds.2.trans (Rat.cast_le.mpr round3hi)⟩

inductive Bracket | p49 | p43 | p41 | p39 | p35 deriving DecidableEq, Repr
structure Band where
  qu : ℕ
  pu : ℕ
  ql : ℕ
  pl : ℕ
def band : Bracket → Band
  | .p49 => ⟨171940427682738454384974395,272519130235098249773351391,
      3473229337418774934657366,5504938256213345873657899⟩
  | .p43 => ⟨205632218873398596256,325919355854421968365,
      7736332199829210068325,12261796429850908150604⟩
  | .p41 => ⟨77692117359936589403,123139092617126647266,
      127940101513462006853,202780263237295321099⟩
  | .p39 => ⟨27444133206411171953,43497921996957973433,
      50247984153525417450,79641170620168673833⟩
  | .p35 => ⟨397560349370386783,630118245525664765,
      4242721909926539673,6724555128221608268⟩
def gap (p : Bracket) : ℚ := (band p).pu*log2lo-(band p).qu*log3hi
def lowerGap (p : Bracket) : ℚ := (band p).ql*log3lo-(band p).pl*log2hi
def threshold (p : Bracket) : ℕ := (band p).qu+(band p).ql

theorem det (p : Bracket) :
    ((band p).pu:ℤ)*(band p).ql-((band p).pl:ℤ)*(band p).qu=1 := by
  cases p <;> norm_num [band]
theorem signs (p : Bracket) :
    0 < (band p).qu ∧ 0 < (band p).ql ∧ 0 < gap p ∧ 0 < lowerGap p := by
  cases p <;> norm_num [band,gap,lowerGap,log2lo,log2hi,log3lo,log3hi]

/-- All positive lattice points with denominator below the sum of the
bracket denominators have positive defect at least the upper gap. -/
theorem unimodular_gap (qu pu ql pl k l : ℕ)
    (hq : 0 < qu) (hql : 0 < ql)
    (hdet : (pu:ℤ)*ql-(pl:ℤ)*qu=1)
    (hk : 0 < k) (hK : k < qu+ql)
    (hU : 0 < (pu:ℝ)*Real.log 2-(qu:ℝ)*Real.log 3)
    (hV : 0 < (ql:ℝ)*Real.log 3-(pl:ℝ)*Real.log 2)
    (hL : 0 ≤ (l:ℝ)*Real.log 2-(k:ℝ)*Real.log 3) :
    (pu:ℝ)*Real.log 2-(qu:ℝ)*Real.log 3 ≤
      (l:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := by
  let a : ℤ := (ql:ℤ)*l-(pl:ℤ)*k
  let b : ℤ := (pu:ℤ)*k-(qu:ℤ)*l
  have hidK : a*(qu:ℤ)+b*(ql:ℤ)=(k:ℤ) := by
    have hh := congrArg (fun z : ℤ => z*(k:ℤ)) hdet
    dsimp [a,b]
    nlinarith only [hh]
  have hidl : a*(pu:ℤ)+b*(pl:ℤ)=(l:ℤ) := by
    have hh := congrArg (fun z : ℤ => z*(l:ℤ)) hdet
    dsimp [a,b]
    nlinarith only [hh]
  have hidKR : (a:ℝ)*(qu:ℝ)+(b:ℝ)*(ql:ℝ)=(k:ℝ) := by exact_mod_cast hidK
  have hidlR : (a:ℝ)*(pu:ℝ)+(b:ℝ)*(pl:ℝ)=(l:ℝ) := by exact_mod_cast hidl
  let U : ℝ := (pu:ℝ)*Real.log 2-(qu:ℝ)*Real.log 3
  let V : ℝ := (ql:ℝ)*Real.log 3-(pl:ℝ)*Real.log 2
  have heq : (l:ℝ)*Real.log 2-(k:ℝ)*Real.log 3=(a:ℝ)*U-(b:ℝ)*V := by
    rw [←hidKR,←hidlR]
    dsimp [U,V]
    ring
  have hb : b ≤ 0 := by
    by_contra! hb
    have hb1 : 1 ≤ b := by omega
    have ha : a ≤ 0 := by
      by_contra! ha
      have ha1 : 1 ≤ a := by omega
      have h1 := mul_le_mul_of_nonneg_right ha1 (show (0:ℤ) ≤ qu by positivity)
      have h2 := mul_le_mul_of_nonneg_right hb1 (show (0:ℤ) ≤ ql by positivity)
      have hKZ : (k:ℤ) < (qu:ℤ)+(ql:ℤ) := by exact_mod_cast hK
      nlinarith only [h1,h2,hidK,hKZ]
    have haR : (a:ℝ) ≤ 0 := by exact_mod_cast ha
    have hbR : (0:ℝ) < b := by exact_mod_cast hb
    have h1 : (a:ℝ)*U ≤ 0 := mul_nonpos_of_nonpos_of_nonneg haR hU.le
    have h2 : 0 < (b:ℝ)*V := mul_pos hbR hV
    linarith
  have ha : 1 ≤ a := by
    by_contra! ha
    have ha0 : a ≤ 0 := by omega
    have h1 := mul_nonpos_of_nonpos_of_nonneg ha0 (show (0:ℤ) ≤ qu by positivity)
    have h2 := mul_nonpos_of_nonpos_of_nonneg hb (show (0:ℤ) ≤ ql by positivity)
    have hkZ : (0:ℤ) < k := by exact_mod_cast hk
    linarith
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (b:ℝ) ≤ 0 := by exact_mod_cast hb
  have h1 : U ≤ (a:ℝ)*U := by simpa only [one_mul] using mul_le_mul_of_nonneg_right haR hU.le
  have h2 : (b:ℝ)*V ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbR hV.le
  linarith

theorem gap_le (p : Bracket) (k l : ℕ) (hk : 0 < k) (hK : k < threshold p)
    (hL : 0 ≤ (l:ℝ)*Real.log 2-(k:ℝ)*Real.log 3) :
    (gap p:ℝ) ≤ (l:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := by
  have hg : (gap p:ℝ) ≤ ((band p).pu:ℝ)*Real.log 2-((band p).qu:ℝ)*Real.log 3 := by
    have h1 := mul_le_mul_of_nonneg_left log2_bounds.1
      (show (0:ℝ) ≤ (band p).pu by positivity)
    have h2 := mul_le_mul_of_nonneg_left log3_bounds.2
      (show (0:ℝ) ≤ (band p).qu by positivity)
    push_cast [gap]
    linarith
  have hv : (lowerGap p:ℝ) ≤ ((band p).ql:ℝ)*Real.log 3-((band p).pl:ℝ)*Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left log3_bounds.1
      (show (0:ℝ) ≤ (band p).ql by positivity)
    have h2 := mul_le_mul_of_nonneg_left log2_bounds.2
      (show (0:ℝ) ≤ (band p).pl by positivity)
    push_cast [lowerGap]
    linarith
  have hp := signs p
  exact hg.trans (unimodular_gap (band p).qu (band p).pu (band p).ql (band p).pl k l
    hp.1 hp.2.1 (det p) hk hK
    ((Rat.cast_pos.mpr hp.2.2.1).trans_le hg)
    ((Rat.cast_pos.mpr hp.2.2.2).trans_le hv) hL)

#print axioms log2_bounds
#print axioms log3_bounds
#print axioms unimodular_gap
#print axioms gap_le
end
end CollatzConjecture.Cap169Lattice

end
-- END Collatz.Community.Ledger.Cap169Lattice

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.Cap169MarkedCore
section

/-!
Scalar population accounting behind the fixed-bracket consumer. Consecutive
high points following the last low marker are charged to a checked D sum;
the checked superadditive C envelope joins all such blocks. Original
marked-population/fixed-bracket authors retain their ideas and credits.
GPT-6.1-Sol. This module asserts neither natural rows nor convergence.
-/
namespace CollatzConjecture.Cap169Marked
open Finset Cap169Profile
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
noncomputable section

def highCount (X : ℕ → ℝ) (B : ℝ) (n : ℕ) : ℕ := by
  classical
  exact ∑ j ∈ range n,if B < X j then 1 else 0

theorem highCount_le (X : ℕ → ℝ) (B : ℝ) (n : ℕ) : highCount X B n ≤ n := by
  classical
  unfold highCount
  calc
    _ ≤ ∑ _j ∈ range n,1 := sum_le_sum (fun j _ => by split_ifs <;> omega)
    _ = n := by simp

theorem highCount_succ (X : ℕ → ℝ) (B : ℝ) (n : ℕ) (h : X n ≤ B) :
    highCount X B (n+1)=highCount X B n := by
  classical
  simp only [highCount,sum_range_succ,not_lt.mpr h,ite_false,add_zero]

theorem highCount_tail (X : ℕ → ℝ) (B : ℝ) (b a : ℕ)
    (h : ∀ j,b ≤ j → j < b+a → B < X j) :
    highCount X B (b+a)=highCount X B b+a := by
  classical
  unfold highCount
  rw [sum_range_add]
  congr 1
  calc
    _ = ∑ _j ∈ range a,1 := by
      apply sum_congr rfl
      intro j hj
      rw [ite_eq_left (h (b+j) (by omega) (by have := mem_range.mp hj;omega))]
    _ = a := by simp

def convolutionRow (bounds D C : Array ℕ) (n : ℕ) : Bool :=
  decide ((∑ j ∈ range n,value bounds (j+1)) ≤ value D n) &&
  (List.range (n+1)).all (fun a =>
    decide (a=0 ∨ value D a+value C (n-a) ≤ value C n))

def convolutionValid (bounds D C : Array ℕ) : Bool :=
  decide (D.size=170 ∧ C.size=170 ∧ value D 0=0 ∧ value C 0=0) &&
  (List.range 170).all (convolutionRow bounds D C)

theorem convolution_sound (bounds D C : Array ℕ)
    (hv : convolutionValid bounds D C=true) :
    (∀ n,n ≤ 169 → (∑ j ∈ range n,value bounds (j+1)) ≤ value D n) ∧
    (∀ a b,0 < a → a+b ≤ 169 → value D a+value C b ≤ value C (a+b)) := by
  have h : (D.size=170 ∧ C.size=170 ∧ value D 0=0 ∧ value C 0=0) ∧
      ∀ n ∈ List.range 170,
        (∑ j ∈ range n,value bounds (j+1)) ≤ value D n ∧
        ∀ a ∈ List.range (n+1),a=0 ∨ value D a+value C (n-a) ≤ value C n := by
    simpa only [convolutionValid,convolutionRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using hv
  refine ⟨?_,?_⟩
  · intro n hn
    exact (h.2 n (List.mem_range.mpr (by omega))).1
  · intro a b ha hab
    have hh := (h.2 (a+b) (List.mem_range.mpr (by omega))).2 a
      (List.mem_range.mpr (by omega))
    simpa only [Nat.add_sub_cancel_left] using hh.resolve_left (by omega)

theorem convolution_mono (bounds D C : Array ℕ)
    (hv : convolutionValid bounds D C=true) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 169) :
    value C i ≤ value C j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h := (convolution_sound bounds D C hv).2 (j-i) i (by omega) (by omega)
    rw [Nat.sub_add_cancel hij] at h
    omega

/-- Every low marker restarts the same checked profile. No independence,
separation, or assumption that a marker is a true trough is required. -/
theorem marked_sum (X : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (bounds D C : Array ℕ) (hv : convolutionValid bounds D C=true)
    (hprofile : ∀ t,X t ≤ B → ∀ j,j ≤ 169 → X (t+j) ≤ (value bounds j:ℝ))
    (h0 : X 0 ≤ B) :
    ∀ n,n ≤ 169 → (∑ j ∈ range n,X j) ≤ (n:ℝ)*B+(value C (highCount X B n):ℝ) := by
  classical
  obtain ⟨hD,hC⟩ := convolution_sound bounds D C hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn0 : n=0
    · subst n
      simp only [range_zero,sum_empty,Nat.cast_zero,zero_mul,zero_add]
      positivity
    let lows := (range n).filter (fun j => X j ≤ B)
    have hmem0 : 0 ∈ lows := mem_filter.mpr ⟨mem_range.mpr (by omega),h0⟩
    have hlows : lows.Nonempty := ⟨0,hmem0⟩
    let b := lows.max' hlows
    have hbmem := max'_mem lows hlows
    have hb : b < n := mem_range.mp (mem_filter.mp hbmem).1
    have hbX : X b ≤ B := (mem_filter.mp hbmem).2
    by_cases he : b+1=n
    · have hc : highCount X B n=highCount X B b := by
        rw [←he]
        exact highCount_succ X B b hbX
      have hh := ih b hb (by omega)
      rw [←he,sum_range_succ]
      rw [highCount_succ X B b hbX]
      push_cast
      nlinarith
    · let a := n-(b+1)
      have ha : 0 < a := by dsimp [a];omega
      have hsum : b+1+a=n := by dsimp [a];omega
      have hprefix := ih (b+1) (by omega) (by omega)
      have hhigh : ∀ j,b+1 ≤ j → j < b+1+a → B < X j := by
        intro j hj hjn
        by_contra! hh
        have hm : j ∈ lows := mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩
        have hjb : j ≤ b := le_max' lows j hm
        omega
      have hcounts : highCount X B n=highCount X B (b+1)+a := by
        rw [←hsum]
        exact highCount_tail X B (b+1) a hhigh
      have hCnat := hC a (highCount X B (b+1)) ha
        (by rw [Nat.add_comm,←hcounts];exact (highCount_le X B n).trans hn)
      have hCR : (value D a:ℝ)+(value C (highCount X B (b+1)):ℝ) ≤
          (value C (highCount X B n):ℝ) := by
        have heq : a+highCount X B (b+1)=highCount X B n := by omega
        rw [heq] at hCnat
        exact_mod_cast hCnat
      have htail : (∑ j ∈ range a,X (b+1+j)) ≤ (value D a:ℝ) := by
        calc
          _ ≤ ∑ j ∈ range a,(value bounds (j+1):ℝ) := by
            apply sum_le_sum
            intro j hj
            have hh := hprofile b hbX (j+1) (by have := mem_range.mp hj;omega)
            simpa only [Nat.add_right_comm,Nat.add_assoc] using hh
          _ ≤ _ := by exact_mod_cast hD a (by omega)
      rw [←hsum,sum_range_add]
      have hnb : ((b+1:ℕ):ℝ)*B ≤ ((b+1+a:ℕ):ℝ)*B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (b+1) a) hB
      rw [hsum] at hnb
      rw [hsum]
      linarith

theorem highCount_scale (X : ℕ → ℝ) (B c : ℝ) (hc : 0 < c) (n : ℕ) :
    highCount (fun j => c*X j) (c*B) n=highCount X B n := by
  classical
  simp only [highCount,mul_lt_mul_iff_right₀ hc]

#print axioms convolution_sound
#print axioms marked_sum
end
end CollatzConjecture.Cap169Marked

end
-- END Collatz.Community.Ledger.Cap169MarkedCore

-- BEGIN unchanged declaration bodies: Collatz.Community.Ledger.KnownRowsProfileCore
section

/-!
Prefix-budget specialization of the existing checked profile replay.
The original profile, exact-window and scalar-rule authors retain credit.
Arrays keep their original 170-entry format; only the summed prefix cap is
parametric. This theorem supplies no numerical profile on its own.
-/
namespace CollatzConjecture.KnownRowsProfileCore
open Finset Cap169Profile
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
noncomputable section

theorem sum_le_cap
    (grid : List Row) (root : ℕ) (bounds : Array ℕ) (steps : Array Step)
    (hv : valid grid root bounds steps=true)
    (X : ℕ → ℝ) (hrules : Rules X grid)
    (h0 : X 0 ≤ (root*scale:ℕ)) (hX : ∀ j,0≤X j)
    (M : ℕ) (hM : M≤169) (K : ℕ)
    (hK : (∑ j ∈ range M,value bounds j) ≤ K*scale)
    (m : ℕ) (hm : m≤M) :
    (∑ j ∈ range m,X j) ≤ (K*scale:ℕ) := by
  have hb := replay grid root bounds steps hv X hrules h0
  have hc : (∑ j ∈ range M,(value bounds j:ℝ)) ≤ (K*scale:ℕ) := by
    exact_mod_cast hK
  calc
    _ ≤ ∑ j ∈ range M,X j :=
      sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => hX i)
    _ ≤ ∑ j ∈ range M,(value bounds j:ℝ) :=
      sum_le_sum (fun j hj => hb j (by have := mem_range.mp hj;omega))
    _ ≤ _ := hc

#check @sum_le_cap
#print axioms sum_le_cap
end
end CollatzConjecture.KnownRowsProfileCore

end
-- END Collatz.Community.Ledger.KnownRowsProfileCore

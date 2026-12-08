import Collatz.Community.Ledger.CyclicOffsetSpacing
import Collatz.Ledger.CycleFormula

/-! Arbitrary common-prefix inflation of Joshua Alsalihi's three-block
spacing example (findings n-0886a9ca25). The total grade is symbolic and may
approach the critical ratio. Only genuinely mixed itineraries are excluded;
the unrestricted cycle obligation remains open. GPT-6.1-Sol. -/
namespace CollatzConjecture.PaddedThreeBlockCycles
set_option autoImplicit false

def tail (j : Fin 3) : List ℕ :=
  if j=0 then [2,1,1,3,1] else if j=1 then [2,2,2,1,1] else [3,1,2,1,1]

def tag (j : Fin 3) : ℕ := if j=0 then 0 else if j=1 then 2 else 3

theorem tail_data (j : Fin 3) :
    (tail j).length=5 ∧ (tail j).sum=8 ∧
      wordNumerator (tail j)=437+108*tag j := by
  fin_cases j <;> decide

theorem tag_le (j : Fin 3) : tag j≤3 := by fin_cases j <;> decide

theorem tag_injective : Function.Injective tag := by decide

theorem actual_block_recurrence (P : List ℕ) (j : Fin 3) (x y : ℕ)
    (h : AffineWord (P++tail j) x y) :
    (2:ℤ)^(P.sum+8)*(y:ℤ)=(3:ℤ)^(P.length+5)*(x:ℤ)+
      243*(wordNumerator P:ℤ)+2^P.sum*(437+108*(tag j:ℤ)) := by
  have hf := affineWord_formula h
  rw [List.sum_append,List.length_append,(tail_data j).1,(tail_data j).2.1,
    wordNumerator_append,(tail_data j).1,(tail_data j).2.2] at hf
  norm_num at hf
  rw [add_assoc]
  exact_mod_cast hf

private theorem power_three_mod_eight (k : ℕ) :
    (3:ℕ)^k%8=1 ∨ (3:ℕ)^k%8=3 := by
  rcases Nat.even_or_odd k with ⟨t,ht⟩ | ⟨t,ht⟩
  · left
    rw [ht,show t+t=2*t by omega,pow_mul,Nat.pow_mod]
    norm_num
  · right
    rw [ht,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num

theorem contracting_gap (L K : ℕ) (hL : 3≤L)
    (h : (3:ℤ)^K<2^L) : 3≤(2:ℤ)^L-3^K := by
  have h2 : (2:ℤ)^L%8=0 := by
    rw [show L=3+(L-3) by omega,pow_add,Int.mul_emod]
    norm_num
  have h3 : (3:ℤ)^K%8=1 ∨ (3:ℤ)^K%8=3 := by
    exact_mod_cast power_three_mod_eight K
  omega

theorem smooth_coprime (L K p n : ℕ) (hL : 0<L) (hK : 0<K) (hn : 0<n) :
    IsCoprime (108*(2:ℤ)^p) (((2:ℤ)^L)^n-((3:ℤ)^K)^n) := by
  have h23 : IsCoprime (2:ℤ) 3 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  have h21 : (2:ℤ) ∣ ((2:ℤ)^L)^n := by
    rw [←pow_mul]
    exact dvd_pow_self 2 (Nat.ne_of_gt (Nat.mul_pos hL hn))
  have h31 : (3:ℤ) ∣ ((3:ℤ)^K)^n := by
    rw [←pow_mul]
    exact dvd_pow_self 3 (Nat.ne_of_gt (Nat.mul_pos hK hn))
  have h2 : IsCoprime (2:ℤ) (((2:ℤ)^L)^n-((3:ℤ)^K)^n) := by
    obtain ⟨z,hz⟩ := h21
    rw [hz,IsCoprime.mul_sub_left_right_iff]
    exact (h23.pow_right (n:=K)).pow_right (n:=n)
  have h3 : IsCoprime (3:ℤ) (((2:ℤ)^L)^n-((3:ℤ)^K)^n) := by
    obtain ⟨z,hz⟩ := h31
    rw [hz,IsCoprime.sub_mul_left_right_iff]
    exact (h23.symm.pow_right (n:=L)).pow_right (n:=n)
  have h108 : IsCoprime (108:ℤ) (((2:ℤ)^L)^n-((3:ℤ)^K)^n) := by
    rw [show (108:ℤ)=2^2*3^3 by norm_num]
    exact (h2.pow_left (m:=2)).mul_left (h3.pow_left (m:=3))
  exact h108.mul_left (h2.pow_left (m:=p))

/-- Every boundary and every block choice coincide at EVERY period. All
offset-spread and full-denominator coprimality premises are supplied here. -/
theorem choices_constant_of_contracting (P : List ℕ) (n : ℕ) (hn : 0<n)
    (x : ℕ → ℕ) (choice : ℕ → Fin 3)
    (hperiod : ∀ i, x (i+n)=x i)
    (hword : ∀ i, AffineWord (P++tail (choice i)) (x i) (x (i+1)))
    (hcontract : (3:ℤ)^(P.length+5)<2^(P.sum+8)) :
    (∀ i j, x i=x j) ∧ (∀ i j, choice i=choice j) := by
  let A : ℤ := 3^(P.length+5)
  let B : ℤ := 2^(P.sum+8)
  let g : ℤ := 108*2^P.sum
  let lo : ℤ := 243*(wordNumerator P:ℤ)+437*2^P.sum
  let b := fun i => lo+g*(tag (choice i):ℤ)
  have hg : 0<g := by dsimp [g];positivity
  have hrec : ∀ i, B*(x (i+1):ℤ)=A*(x i:ℤ)+b i := by
    intro i
    have hh := actual_block_recurrence P (choice i) (x i) (x (i+1)) (hword i)
    dsimp [A,B,b,lo,g]
    linear_combination hh
  have hb : ∀ i, lo≤b i ∧ b i≤lo+3*g := by
    intro i
    have hh : (tag (choice i):ℤ)≤3 := by exact_mod_cast tag_le (choice i)
    have hh0 : (0:ℤ)≤tag (choice i) := by positivity
    dsimp [b]
    constructor <;> nlinarith
  have hspan : lo+3*g-lo≤g*(B-A) := by
    have hh := contracting_gap (P.sum+8) (P.length+5) (by omega) hcontract
    change 3≤B-A at hh
    nlinarith
  have hres : ∀ i j, g ∣ b i-b j := by
    intro i j
    refine ⟨(tag (choice i):ℤ)-tag (choice j),?_⟩
    dsimp [b]
    ring
  have hcop : IsCoprime g (B^n-A^n) :=
    smooth_coprime (P.sum+8) (P.length+5) P.sum n (by omega) (by omega) hn
  have he := CyclicOffsetSpacing.constant_of_spacing A B g lo (lo+3*g) n
    (fun i => (x i:ℤ)) b hn (by dsimp [A];positivity) hg
    (fun i => by exact_mod_cast hperiod i) hrec hb hspan hres hcop
  have hx : ∀ i j, x i=x j := by intro i j;exact_mod_cast he i j
  refine ⟨hx,?_⟩
  intro i j
  have hi := hrec i
  have hj := hrec j
  rw [he (i+1) (j+1),he i j] at hi
  have hb' : b i=b j := by omega
  have ht : (tag (choice i):ℤ)=tag (choice j) := by
    dsimp [b] at hb'
    nlinarith
  apply tag_injective
  exact_mod_cast ht

theorem contracting_of_periodic (P : List ℕ) (n : ℕ) (hn : 0<n)
    (x : ℕ → ℕ) (choice : ℕ → Fin 3)
    (hperiod : ∀ i, x (i+n)=x i)
    (hword : ∀ i, AffineWord (P++tail (choice i)) (x i) (x (i+1))) :
    (3:ℤ)^(P.length+5)<2^(P.sum+8) := by
  by_contra hbad
  have hBA : (2:ℤ)^(P.sum+8)≤3^(P.length+5) := le_of_not_gt hbad
  have hs : StrictMono (fun i => (x i:ℤ)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have hh := actual_block_recurrence P (choice i) (x i) (x (i+1)) (hword i)
    have hb : (0:ℤ)<243*(wordNumerator P:ℤ)+
        2^P.sum*(437+108*(tag (choice i):ℤ)) := by positivity
    have hx : (0:ℤ)≤x i := by positivity
    have hm := mul_le_mul_of_nonneg_right hBA hx
    have ht : (2:ℤ)^(P.sum+8)*(x i:ℤ)<2^(P.sum+8)*(x (i+1):ℤ) := by linarith
    exact (mul_lt_mul_iff_right₀ (by positivity : (0:ℤ)<2^(P.sum+8))).mp ht
  have hh := hs hn
  change (x 0:ℤ)<x n at hh
  have hp : x n=x 0 := by simpa only [Nat.zero_add] using hperiod 0
  rw [hp] at hh
  exact (lt_irrefl _) hh

/-- No contraction, spacing, congruence, or factorization premise is supplied
by the caller. Only the actual periodic word trajectory is assumed. -/
theorem choices_constant (P : List ℕ) (n : ℕ) (hn : 0<n)
    (x : ℕ → ℕ) (choice : ℕ → Fin 3)
    (hperiod : ∀ i, x (i+n)=x i)
    (hword : ∀ i, AffineWord (P++tail (choice i)) (x i) (x (i+1))) :
    (∀ i j, x i=x j) ∧ (∀ i j, choice i=choice j) :=
  choices_constant_of_contracting P n hn x choice hperiod hword
    (contracting_of_periodic P n hn x choice hperiod hword)

theorem no_mixed_periodic_trajectory (P : List ℕ) (n : ℕ) (hn : 0<n)
    (x : ℕ → ℕ) (choice : ℕ → Fin 3)
    (hperiod : ∀ i, x (i+n)=x i)
    (hword : ∀ i, AffineWord (P++tail (choice i)) (x i) (x (i+1)))
    (hmix : ∃ i j, choice i≠choice j) : False := by
  obtain ⟨i,j,hij⟩ := hmix
  exact hij ((choices_constant P n hn x choice hperiod hword).2 i j)

/-- A positive valuation prefix realizes every total grade K>=6,L-K>=3.
Thus arbitrary common padding is not restricted to the original 8/5 grade. -/
theorem every_grade_has_prefix (L K : ℕ) (hK : 6≤K) (hL : K+3≤L) :
    ∃ P : List ℕ, (∀ a∈P,0<a) ∧ P.length+5=K ∧ P.sum+8=L := by
  refine ⟨List.replicate (K-6) 1++[L-K-2],?_,?_,?_⟩
  · intro a ha
    simp only [List.mem_append,List.mem_replicate,List.mem_singleton] at ha
    rcases ha with ⟨_,rfl⟩ | rfl <;> omega
  · simp only [List.length_append,List.length_replicate,List.length_singleton]
    omega
  · simp only [List.sum_append,List.sum_replicate,List.sum_singleton,smul_eq_mul,mul_one]
    omega

#print axioms actual_block_recurrence
#print axioms contracting_gap
#print axioms smooth_coprime
#print axioms choices_constant
#print axioms contracting_of_periodic
#print axioms no_mixed_periodic_trajectory
#print axioms every_grade_has_prefix
end CollatzConjecture.PaddedThreeBlockCycles

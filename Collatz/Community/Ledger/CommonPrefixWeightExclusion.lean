import Collatz.Community.Ledger.CommonPrefixWordExclusion

/-! Complementary common-prefix family: the prefix SUM dominates tail LENGTH.
The accepted length-versus-excess family and crossing proof are imported
unchanged. Same original phase-congruence/uniqueness authors credited.
No mathematical priority or general Collatz claim. GPT-6.1-Sol. -/
namespace CollatzConjecture.CommonPrefixWeightCycleFamilies
open CommonPrefixCycleFamilies
set_option autoImplicit false

theorem boundaries_constant (P : List ℕ) (n r S : ℕ) (hn : 0<n) (hr : 0<r)
    (u : ℕ → List ℕ) (x : ℕ → ℕ)
    (hlen : ∀ i, (u i).length=r) (hsum : ∀ i, (u i).sum=S)
    (hpos : ∀ i a, a∈u i → 0<a) (hprefix : r≤P.sum)
    (hperiod : ∀ i, x (i+n)=x i)
    (hword : ∀ i, AffineWord (P++u i) (x i) (x (i+1))) :
    ∀ i j, x i=x j := by
  let A : ℤ := 3^(P.length+r)
  let B : ℤ := 2^(P.sum+S)
  let g : ℤ := 2^P.sum
  let lo : ℤ := 3^r*(wordNumerator P:ℤ)
  let W : ℤ := 2^(S-r)*3^r
  let b := fun i => lo+g*(wordNumerator (u i):ℤ)
  have hA : 0<A := by dsimp [A];positivity
  have hB : 0<B := by dsimp [B];positivity
  have hg : 0<g := by dsimp [g];positivity
  have hrec : ∀ i, B*(x (i+1):ℤ)=A*(x i:ℤ)+b i := by
    intro i
    have ht := affineWord_formula (hword i)
    rw [List.sum_append,List.length_append,wordNumerator_append,hlen i,hsum i] at ht
    dsimp [A,B,b,lo,g]
    exact_mod_cast ht
  have hb : ∀ i, lo≤b i ∧ b i≤lo+g*W := by
    intro i
    have ht := (numerator_lt (hpos i)).le
    rw [hlen i,hsum i] at ht
    have ht' : (wordNumerator (u i):ℤ)≤W := by
      dsimp [W]
      exact_mod_cast ht
    have hzero : (0:ℤ)≤wordNumerator (u i) := by positivity
    dsimp only [b]
    constructor <;> nlinarith
  have hSr : r≤S := by
    have hh := CommonPrefixCycleFamilies.length_le_sum (hpos 0)
    simpa only [hlen,hsum] using hh
  have hWB : W<B := by
    have h3 : (3:ℕ)^r<4^r := Nat.pow_lt_pow_left (by decide) hr.ne'
    have hh : (2:ℕ)^(S-r)*3^r<2^(P.sum+S) := by
      calc
        (2:ℕ)^(S-r)*3^r<2^(S-r)*4^r := by
          exact Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _=2^(S+r) := by
          rw [show (4:ℕ)=2^2 by norm_num,←pow_mul,←pow_add]
          congr 1
          omega
        _≤2^(P.sum+S) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [W,B]
    exact_mod_cast hh
  have hspan : lo+g*W-lo<g*(A+B) := by
    nlinarith [mul_lt_mul_of_pos_left hWB hg,mul_pos hg hA]
  have hres : ∀ i j, g∣b i-b j := by
    intro i j
    refine ⟨(wordNumerator (u i):ℤ)-wordNumerator (u j),?_⟩
    dsimp [b]
    ring
  have hS : 0<S := by
    have hh := length_le_sum (hpos 0)
    rw [hlen 0,hsum 0] at hh
    omega
  have hcop : IsCoprime g (B^n-A^n) := by
    apply (PaddedThreeBlockCycles.smooth_coprime (P.sum+S) (P.length+r) P.sum n
      (by omega) (by omega) hn).of_isCoprime_of_dvd_left
    exact ⟨108,by dsimp [g];ring⟩
  have he := CyclicLatticeCrossing.constant_of_lattice_span A B g lo (lo+g*W) n
    (fun i => (x i:ℤ)) b hn hA hB hg
    (fun i => by exact_mod_cast hperiod i) hrec hb hspan hres hcop
  intro i j
  exact_mod_cast he i j

theorem tails_constant (P : List ℕ) (n r S : ℕ) (hn : 0<n) (hr : 0<r)
    (u : ℕ → List ℕ) (x : ℕ → ℕ)
    (hP : ∀ a∈P,0<a)
    (hlen : ∀ i, (u i).length=r) (hsum : ∀ i, (u i).sum=S)
    (hpos : ∀ i a, a∈u i → 0<a) (hprefix : r≤P.sum)
    (hperiod : ∀ i, x (i+n)=x i)
    (hword : ∀ i, AffineWord (P++u i) (x i) (x (i+1)))
    (hodd : Odd (x 0)) : ∀ i j, u i=u j := by
  have he := boundaries_constant P n r S hn hr u x hlen hsum hpos hprefix hperiod hword
  have hw : ∀ i, AffineWord (P++u i) (x 0) (x 0) := by
    intro i
    simpa only [he i 0,he (i+1) 0] using hword i
  have hp : ∀ i a, a∈P++u i → 0<a := by
    intro i a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact hP a ha
    · exact hpos i a ha
  intro i j
  have hh := FirstHitOddWords.positive_affineWord_unique_of_sum
    (hw i) (hw j) (hp i) (hp j) hodd
    (by simp only [List.sum_append,hsum])
  exact List.append_cancel_left hh


/-- These grades violate the old prefix-length hypothesis and include
arbitrarily large grades approaching log2(3) from above. -/
theorem complementary_grades (r L : ℕ) (_hr : 2≤r) (hL : 3*r<L) :
    ∃ P : List ℕ, (∀ a∈P,0<a) ∧ r≤P.sum ∧
      P.length<(L-r)-r ∧ P.length+r=2*r ∧ P.sum+(L-r)=L := by
  refine ⟨List.replicate r 1,?_,?_,?_,?_,?_⟩
  · intro a ha
    have he : a=1 := (List.mem_replicate.mp ha).2
    omega
  · simp only [List.sum_replicate,smul_eq_mul,mul_one]
    exact le_rfl
  · simp only [List.length_replicate]
    omega
  · simp only [List.length_replicate]
    omega
  · simp only [List.sum_replicate,smul_eq_mul,mul_one]
    omega

#print axioms complementary_grades
#print axioms boundaries_constant
#print axioms tails_constant
end CollatzConjecture.CommonPrefixWeightCycleFamilies

namespace CollatzConjecture.CommonPrefixWeightExclusion
open CommonPrefixWordExclusion
set_option autoImplicit false

private def boundary (P : List ℕ) (cs : List (List ℕ)) (i : ℕ) : ℕ :=
  cycleValue (word P (cs.drop i)++word P (cs.take i))

private theorem split_word (P : List ℕ) (cs : List (List ℕ)) (i : ℕ) :
    word P cs=word P (cs.take i)++word P (cs.drop i) := by
  unfold word
  rw [←List.flatMap_append,List.take_append_drop]

private theorem split_affine {u v : List ℕ} {x z : ℕ}
    (h : AffineWord (u++v) x z) :
    ∃ y, AffineWord u x y ∧ AffineWord v y z := by
  induction u generalizing x with
  | nil => exact ⟨x,AffineWord.nil x,h⟩
  | cons a u ih =>
      cases h with
      | cons hstep hrest =>
          obtain ⟨y,hy,hv⟩ := ih hrest
          exact ⟨y,AffineWord.cons hstep hy,hv⟩

private theorem endpoint_unique {u : List ℕ} {x y z : ℕ}
    (h : AffineWord u x y) (h' : AffineWord u x z) : y=z := by
  exact Nat.mul_left_cancel (by positivity : 0<(2:ℕ)^u.sum)
    ((affineWord_formula h).trans (affineWord_formula h').symm)

private theorem prefix_path (P : List ℕ) (cs : List (List ℕ))
    (hd : 0<cycleDenominator (word P cs))
    (hi : (cycleRoot (word P cs)).den=1) (i : ℕ) :
    AffineWord (word P (cs.take i)) (cycleValue (word P cs)) (boundary P cs i) := by
  have hs := split_word P cs i
  have hd' : 0<cycleDenominator (word P (cs.take i)++word P (cs.drop i)) := by
    rw [←hs]
    exact hd
  have hi' : (cycleRoot (word P (cs.take i)++word P (cs.drop i))).den=1 := by
    rw [←hs]
    exact hi
  dsimp only [boundary]
  simpa only [←hs] using
    affineWord_prefix_of_integral_root (word P (cs.take i)) (word P (cs.drop i)) hd' hi'

private theorem boundary_step (P : List ℕ) (cs : List (List ℕ))
    (hd : 0<cycleDenominator (word P cs))
    (hi : (cycleRoot (word P cs)).den=1) (i : ℕ) (hr : i<cs.length) :
    AffineWord (P++cs[i]) (boundary P cs i) (boundary P cs (i+1)) := by
  have htake : word P (cs.take (i+1))=word P (cs.take i)++(P++cs[i]) := by
    unfold word
    rw [List.take_succ_eq_append_getElem hr,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hh := prefix_path P cs hd hi (i+1)
  rw [htake] at hh
  obtain ⟨y,hy,hstep⟩ := split_affine hh
  have he : y=boundary P cs i := endpoint_unique hy (prefix_path P cs hd hi i)
  simpa only [he] using hstep

private theorem boundary_next_mod (P : List ℕ) (cs : List (List ℕ))
    (r : ℕ) (hr : r<cs.length) :
    boundary P cs ((r+1)%cs.length)=boundary P cs (r+1) := by
  by_cases h : r+1=cs.length
  · rw [h,Nat.mod_self]
    simp [boundary,word]
  · rw [Nat.mod_eq_of_lt (by omega : r+1<cs.length)]

/-- Every mixed finite word from the full equal-grade positive-tail alphabet
is nonintegral when the common prefix valuation sum dominates tail length.
No periodic trajectory or arithmetic closing estimate is supplied. -/
theorem denominator_ne_one (P : List ℕ) (cs : List (List ℕ)) (r S : ℕ)
    (hr : 0<r) (hP : ∀ a∈P,0<a)
    (hlen : ∀ u∈cs,u.length=r) (hsum : ∀ u∈cs,u.sum=S)
    (hpos : ∀ u∈cs,∀ a∈u,0<a) (hprefix : r≤P.sum)
    (i j : Fin cs.length) (hmix : cs.get i≠cs.get j)
    (hd : 0<cycleDenominator (word P cs)) :
    (cycleRoot (word P cs)).den≠1 := by
  intro hi
  have hn : 0<cs.length := Nat.zero_lt_of_lt i.isLt
  let x := fun m => boundary P cs (m%cs.length)
  let choice := fun m => cs.get ⟨m%cs.length,Nat.mod_lt m hn⟩
  have hperiod : ∀ m, x (m+cs.length)=x m := by
    intro m
    dsimp only [x]
    rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
  have hword : ∀ m, AffineWord (P++choice m) (x m) (x (m+1)) := by
    intro m
    dsimp only [x,choice]
    have hnext : (m+1)%cs.length=(m%cs.length+1)%cs.length := by
      simp only [Nat.add_mod,Nat.mod_mod]
    rw [hnext,boundary_next_mod P cs (m%cs.length) (Nat.mod_lt m hn)]
    exact boundary_step P cs hd hi (m%cs.length) (Nat.mod_lt m hn)
  have hlen' : ∀ m,(choice m).length=r := by
    intro m
    exact hlen _ (List.get_mem _ _)
  have hsum' : ∀ m,(choice m).sum=S := by
    intro m
    exact hsum _ (List.get_mem _ _)
  have hpos' : ∀ m a,a∈choice m → 0<a := by
    intro m a ha
    exact hpos _ (List.get_mem _ _) a ha
  have hodd : Odd (x 0) := by
    have hh := Nat.not_even_iff_odd.mp
      (cycleValue_not_even hd hi (word_positive P cs hP hpos))
    simpa [x,boundary,word] using hh
  have hc := CommonPrefixWeightCycleFamilies.tails_constant P cs.length r S hn hr
    choice x hP hlen' hsum' hpos' hprefix hperiod hword hodd
  have hci : choice i.val=cs.get i := by
    dsimp only [choice]
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  have hcj : choice j.val=cs.get j := by
    dsimp only [choice]
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt j.isLt
  exact hmix (hci.symm.trans ((hc i.val j.val).trans hcj))

#print axioms denominator_ne_one
end CollatzConjecture.CommonPrefixWeightExclusion

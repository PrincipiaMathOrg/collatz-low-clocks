import Collatz.Community.Ledger.CommonPrefixWeightExclusion

/-! Two-stage actual cycle exclusion. The next stage's prefix pays the
current stage's uncertainty, with different input/output residue spacings.
Existing numerator, order, realization and word-uniqueness proofs imported.
Joshua Alsalihi/original canonical authors credited. GPT-6.1-Sol. -/
namespace CollatzConjecture.TwoStagePrefixExclusion
set_option autoImplicit false

private theorem full_positive (P u : List ℕ) (hP : ∀ a∈P,0<a)
    (hu : ∀ a∈u,0<a) : ∀ a∈P++u,0<a := by
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact hP a ha
  · exact hu a ha

theorem prefix_lattice (P : List ℕ) (r R : ℕ) (u : ℕ → List ℕ) (x z : ℕ → ℕ)
    (hlen : ∀ i,(u i).length=r) (hsum : ∀ i,(u i).sum=R)
    (hw : ∀ i,AffineWord (P++u i) (x i) (z i)) :
    ∀ i j,(2:ℤ)^P.sum∣(x i:ℤ)-x j := by
  have hrec (i : ℕ) : (2:ℤ)^(P.sum+R)*(z i:ℤ)=
      3^(P.length+r)*(x i:ℤ)+3^r*(wordNumerator P:ℤ)+
        2^P.sum*(wordNumerator (u i):ℤ) := by
    have ht := affineWord_formula (hw i)
    rw [List.sum_append,List.length_append,wordNumerator_append,hlen i,hsum i] at ht
    rw [add_assoc]
    exact_mod_cast ht
  have hcop : IsCoprime ((2:ℤ)^P.sum) (3^(P.length+r)) := by
    have h23 : IsCoprime (2:ℤ) 3 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
    exact (h23.pow_left (m:=P.sum)).pow_right (n:=P.length+r)
  intro i j
  apply hcop.dvd_of_dvd_mul_left
  refine ⟨(2:ℤ)^R*((z i:ℤ)-z j)-
    ((wordNumerator (u i):ℤ)-wordNumerator (u j)),?_⟩
  have hi := hrec i
  have hj := hrec j
  rw [pow_add] at hi hj
  linear_combination -hi+hj

theorem endpoint_determinacy (P : List ℕ) (r R : ℕ)
    (u : ℕ → List ℕ) (x z : ℕ → ℕ)
    (hP : ∀ a∈P,0<a) (hu : ∀ i a,a∈u i → 0<a)
    (hlen : ∀ i,(u i).length=r) (hsum : ∀ i,(u i).sum=R)
    (hw : ∀ i,AffineWord (P++u i) (x i) (z i))
    (i j : ℕ) (he : x i=x j) : z i=z j := by
  have hi := iterate_of_affineWord (hw i) (full_positive P (u i) hP (hu i))
  have hj := iterate_of_affineWord (hw j) (full_positive P (u j) hP (hu j))
  simp only [List.length_append,List.sum_append,hlen,hsum] at hi hj
  rw [he] at hi
  exact hi.symm.trans hj

/-- Different lattice spacings are supplied by the two actual prefixes. -/
theorem stage_order (P Q : List ℕ) (r R : ℕ) (hr : 0<r)
    (u : ℕ → List ℕ) (x z : ℕ → ℕ)
    (hP : ∀ a∈P,0<a) (hu : ∀ i a,a∈u i → 0<a)
    (hlen : ∀ i,(u i).length=r) (hsum : ∀ i,(u i).sum=R)
    (hw : ∀ i,AffineWord (P++u i) (x i) (z i))
    (hz : ∀ i j,(2:ℤ)^Q.sum∣(z i:ℤ)-z j) (hpay : r≤Q.sum) :
    ∀ i j,x i≤x j → z i≤z j := by
  let A : ℤ := 3^(P.length+r)
  let B : ℤ := 2^(P.sum+R)
  let g : ℤ := 2^P.sum
  let h : ℤ := 2^Q.sum
  let lo : ℤ := 3^r*(wordNumerator P:ℤ)
  let W : ℤ := 2^(R-r)*3^r
  let b := fun i => lo+g*(wordNumerator (u i):ℤ)
  have hA : 0<A := by dsimp [A];positivity
  have hB : 0<B := by dsimp [B];positivity
  have hg : 0<g := by dsimp [g];positivity
  have hh : 0<h := by dsimp [h];positivity
  have hrec (i : ℕ) : B*(z i:ℤ)=A*(x i:ℤ)+b i := by
    have ht := affineWord_formula (hw i)
    rw [List.sum_append,List.length_append,wordNumerator_append,hlen i,hsum i] at ht
    dsimp [A,B,b,lo,g]
    exact_mod_cast ht
  have hb (i : ℕ) : lo≤b i ∧ b i≤lo+g*W := by
    have ht := (CommonPrefixCycleFamilies.numerator_lt (hu i)).le
    rw [hlen i,hsum i] at ht
    have ht' : (wordNumerator (u i):ℤ)≤W := by dsimp [W];exact_mod_cast ht
    have hn : (0:ℤ)≤wordNumerator (u i) := by positivity
    dsimp [b]
    constructor <;> nlinarith
  have hR : r≤R := by
    have ht := CommonPrefixCycleFamilies.length_le_sum (hu 0)
    simpa only [hlen,hsum] using ht
  have hbudget : g*W<B*h := by
    have h3 : (3:ℕ)^r<4^r := Nat.pow_lt_pow_left (by decide) hr.ne'
    have ht : (2:ℕ)^(R-r)*3^r<2^(R+Q.sum) := by
      calc
        (2:ℕ)^(R-r)*3^r<2^(R-r)*4^r :=
          Nat.mul_lt_mul_of_pos_left h3 (by positivity)
        _=2^(R+r) := by
          rw [show (4:ℕ)=2^2 by norm_num,←pow_mul,←pow_add]
          congr 1
          omega
        _≤2^(R+Q.sum) := Nat.pow_le_pow_right (by decide) (by omega)
    have ht' : W<(2:ℤ)^(R+Q.sum) := by dsimp [W];exact_mod_cast ht
    have hm := mul_lt_mul_of_pos_left ht' hg
    dsimp [g,B,h] at *
    simpa only [pow_add,mul_assoc] using hm
  have hx := prefix_lattice P r R u x z hlen hsum hw
  intro i j hij
  by_cases he : x i=x j
  · exact (endpoint_determinacy P r R u x z hP hu hlen hsum hw i j he).le
  · by_contra hn
    have hin : g≤(x j:ℤ)-x i := Int.le_of_dvd (by omega) (hx j i)
    have hout : h≤(z i:ℤ)-z j := Int.le_of_dvd (by omega) (hz i j)
    have hi := hrec i
    have hj := hrec j
    have hbi := hb i
    have hbj := hb j
    nlinarith [mul_le_mul_of_nonneg_left hin hA.le,
      mul_le_mul_of_nonneg_left hout hB.le]

theorem two_stage_constant (P Q : List ℕ) (r R s S n : ℕ)
    (hr : 0<r) (hs : 0<s) (hn : 0<n)
    (u v : ℕ → List ℕ) (x y : ℕ → ℕ)
    (hP : ∀ a∈P,0<a) (hQ : ∀ a∈Q,0<a)
    (hu : ∀ i a,a∈u i → 0<a) (hv : ∀ i a,a∈v i → 0<a)
    (hul : ∀ i,(u i).length=r) (hus : ∀ i,(u i).sum=R)
    (hvl : ∀ i,(v i).length=s) (hvs : ∀ i,(v i).sum=S)
    (hA : ∀ i,AffineWord (P++u i) (x i) (y i))
    (hB : ∀ i,AffineWord (Q++v i) (y i) (x (i+1)))
    (hpayA : r≤Q.sum) (hpayB : s≤P.sum)
    (hperiod : ∀ i,x (i+n)=x i) (hodd : Odd (x 0)) :
    (∀ i j,u i=u j) ∧ (∀ i j,v i=v j) := by
  have hxlat := prefix_lattice P r R u x y hul hus hA
  have hylat := prefix_lattice Q s S v y (fun i => x (i+1)) hvl hvs hB
  have hordA := stage_order P Q r R hr u x y hP hu hul hus hA hylat hpayA
  have hordB := stage_order Q P s S hs v y (fun i => x (i+1)) hQ hv hvl hvs hB
    (fun i j => hxlat (i+1) (j+1)) hpayB
  have hx : ∀ i j,x i=x j := by
    have hh := CyclicOffsetSpacing.periodic_order_constant n hn (fun i => (x i:ℤ))
      (fun i => by exact_mod_cast hperiod i)
      (fun i j hij => by exact_mod_cast hordB i j (hordA i j (by exact_mod_cast hij)))
    intro i j
    exact_mod_cast hh i j
  have hy : ∀ i j,y i=y j := fun i j =>
    endpoint_determinacy P r R u x y hP hu hul hus hA i j (hx i j)
  have hwA : ∀ i,AffineWord (P++u i) (x 0) (y 0) := by
    intro i
    simpa only [hx i 0,hy i 0] using hA i
  have hwB : ∀ i,AffineWord (Q++v i) (y 0) (x 0) := by
    intro i
    simpa only [hy i 0,hx (i+1) 0] using hB i
  have hyodd : Odd (y 0) := FirstHitOddWords.positive_affineWord_source_odd
    (hwB 0) (full_positive Q (v 0) hQ (hv 0)) hodd
  constructor
  · intro i j
    have hh := FirstHitOddWords.positive_affineWord_unique_of_sum
      (hwA i) (hwA j) (full_positive P (u i) hP (hu i))
      (full_positive P (u j) hP (hu j)) hyodd
      (by simp only [List.sum_append,hus])
    exact List.append_cancel_left hh
  · intro i j
    have hh := FirstHitOddWords.positive_affineWord_unique_of_sum
      (hwB i) (hwB j) (full_positive Q (v i) hQ (hv i))
      (full_positive Q (v j) hQ (hv j)) hodd
      (by simp only [List.sum_append,hvs])
    exact List.append_cancel_left hh

#print axioms two_stage_constant

def block (P Q : List ℕ) (c : List ℕ × List ℕ) : List ℕ :=
  P++c.1++Q++c.2

def word (P Q : List ℕ) (cs : List (List ℕ × List ℕ)) : List ℕ :=
  cs.flatMap (block P Q)

private def boundary (P Q : List ℕ) (cs : List (List ℕ × List ℕ)) (i : ℕ) : ℕ :=
  cycleValue (word P Q (cs.drop i)++word P Q (cs.take i))

private theorem split_word (P Q : List ℕ) (cs : List (List ℕ × List ℕ)) (i : ℕ) :
    word P Q cs=word P Q (cs.take i)++word P Q (cs.drop i) := by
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

private theorem prefix_path (P Q : List ℕ) (cs : List (List ℕ × List ℕ))
    (hd : 0<cycleDenominator (word P Q cs))
    (hi : (cycleRoot (word P Q cs)).den=1) (i : ℕ) :
    AffineWord (word P Q (cs.take i)) (cycleValue (word P Q cs)) (boundary P Q cs i) := by
  have hs := split_word P Q cs i
  have hd' : 0<cycleDenominator (word P Q (cs.take i)++word P Q (cs.drop i)) := by
    rw [←hs]
    exact hd
  have hi' : (cycleRoot (word P Q (cs.take i)++word P Q (cs.drop i))).den=1 := by
    rw [←hs]
    exact hi
  dsimp only [boundary]
  simpa only [←hs] using
    affineWord_prefix_of_integral_root (word P Q (cs.take i)) (word P Q (cs.drop i)) hd' hi'

private theorem boundary_step (P Q : List ℕ) (cs : List (List ℕ × List ℕ))
    (hd : 0<cycleDenominator (word P Q cs))
    (hi : (cycleRoot (word P Q cs)).den=1) (i : ℕ) (hr : i<cs.length) :
    AffineWord (block P Q cs[i]) (boundary P Q cs i) (boundary P Q cs (i+1)) := by
  have htake : word P Q (cs.take (i+1))=word P Q (cs.take i)++(block P Q cs[i]) := by
    unfold word
    rw [List.take_succ_eq_append_getElem hr,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hh := prefix_path P Q cs hd hi (i+1)
  rw [htake] at hh
  obtain ⟨y,hy,hstep⟩ := split_affine hh
  have he : y=boundary P Q cs i := endpoint_unique hy (prefix_path P Q cs hd hi i)
  simpa only [he] using hstep

private theorem boundary_next_mod (P Q : List ℕ) (cs : List (List ℕ × List ℕ))
    (r : ℕ) (hr : r<cs.length) :
    boundary P Q cs ((r+1)%cs.length)=boundary P Q cs (r+1) := by
  by_cases h : r+1=cs.length
  · rw [h,Nat.mod_self]
    simp [boundary,word]
  · rw [Nat.mod_eq_of_lt (by omega : r+1<cs.length)]


theorem word_positive (P Q : List ℕ) (cs : List (List ℕ × List ℕ))
    (hP : ∀ a∈P,0<a) (hQ : ∀ a∈Q,0<a)
    (hu : ∀ c∈cs,∀ a∈c.1,0<a) (hv : ∀ c∈cs,∀ a∈c.2,0<a) :
    ∀ a∈word P Q cs,0<a := by
  intro a ha
  simp only [word,List.mem_flatMap] at ha
  obtain ⟨c,hc,ha⟩ := ha
  simp only [block,List.mem_append] at ha
  rcases ha with ((ha|ha)|ha)|ha
  · exact hP a ha
  · exact hu c hc a ha
  · exact hQ a ha
  · exact hv c hc a ha

/-- Complete actual cycle-root exclusion; the list of stage pairs is free. -/
theorem denominator_ne_one (P Q : List ℕ) (cs : List (List ℕ × List ℕ))
    (r R s S : ℕ) (hr : 0<r) (hs : 0<s)
    (hP : ∀ a∈P,0<a) (hQ : ∀ a∈Q,0<a)
    (hu : ∀ c∈cs,∀ a∈c.1,0<a) (hv : ∀ c∈cs,∀ a∈c.2,0<a)
    (hgu : ∀ c∈cs,c.1.length=r ∧ c.1.sum=R)
    (hgv : ∀ c∈cs,c.2.length=s ∧ c.2.sum=S)
    (hpayA : r≤Q.sum) (hpayB : s≤P.sum)
    (i j : Fin cs.length) (hmix : cs.get i≠cs.get j)
    (hd : 0<cycleDenominator (word P Q cs)) :
    (cycleRoot (word P Q cs)).den≠1 := by
  intro hi
  have hn : 0<cs.length := Nat.zero_lt_of_lt i.isLt
  let x := fun m => boundary P Q cs (m%cs.length)
  let choice := fun m => cs.get ⟨m%cs.length,Nat.mod_lt m hn⟩
  let u := fun m => (choice m).1
  let v := fun m => (choice m).2
  have hperiod : ∀ m,x (m+cs.length)=x m := by
    intro m
    dsimp only [x]
    rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
  have hmacro : ∀ m,AffineWord (block P Q (choice m)) (x m) (x (m+1)) := by
    intro m
    dsimp only [x,choice]
    have hnext : (m+1)%cs.length=(m%cs.length+1)%cs.length := by
      simp only [Nat.add_mod,Nat.mod_mod]
    rw [hnext,boundary_next_mod P Q cs (m%cs.length) (Nat.mod_lt m hn)]
    exact boundary_step P Q cs hd hi (m%cs.length) (Nat.mod_lt m hn)
  have hmid : ∀ m,∃ y,AffineWord (P++u m) (x m) y ∧
      AffineWord (Q++v m) y (x (m+1)) := by
    intro m
    apply split_affine
    simpa only [block,u,v,List.append_assoc] using hmacro m
  let y := fun m => Classical.choose (hmid m)
  have hA : ∀ m,AffineWord (P++u m) (x m) (y m) :=
    fun m => (Classical.choose_spec (hmid m)).1
  have hB : ∀ m,AffineWord (Q++v m) (y m) (x (m+1)) :=
    fun m => (Classical.choose_spec (hmid m)).2
  have hul : ∀ m,(u m).length=r := fun m => (hgu _ (List.get_mem _ _)).1
  have hus : ∀ m,(u m).sum=R := fun m => (hgu _ (List.get_mem _ _)).2
  have hvl : ∀ m,(v m).length=s := fun m => (hgv _ (List.get_mem _ _)).1
  have hvs : ∀ m,(v m).sum=S := fun m => (hgv _ (List.get_mem _ _)).2
  have hup : ∀ m a,a∈u m → 0<a := fun m a ha => hu _ (List.get_mem _ _) a ha
  have hvp : ∀ m a,a∈v m → 0<a := fun m a ha => hv _ (List.get_mem _ _) a ha
  have hodd : Odd (x 0) := by
    have hh := Nat.not_even_iff_odd.mp
      (cycleValue_not_even hd hi (word_positive P Q cs hP hQ hu hv))
    simpa [x,boundary,word] using hh
  have hc := two_stage_constant P Q r R s S cs.length hr hs hn u v x y hP hQ
    hup hvp hul hus hvl hvs hA hB hpayA hpayB hperiod hodd
  have hepair : choice i.val=choice j.val := Prod.ext (hc.1 i.val j.val) (hc.2 i.val j.val)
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
  exact hmix (hci.symm.trans (hepair.trans hcj))

/-- An unbounded macro-grade family fails both previous prefix tests at
each natural cut, while satisfying both cross-stage conditions. -/
theorem complementary_grades (t H : ℕ) (ht : 2≤t) (hH : 5*t<H) :
    let P := List.replicate (2*t) 1
    let Q := List.replicate t 1
    t≤Q.sum ∧ 2*t≤P.sum ∧
      P.length+t+Q.length+2*t=6*t ∧
      P.sum+3*t+Q.sum+(H-3*t)=3*t+H ∧
      P.sum<t+Q.length+2*t ∧ Q.sum<2*t+P.length+t ∧
      P.length<(3*t+Q.sum+(H-3*t))-(t+Q.length+2*t) ∧
      Q.length<((H-3*t)+P.sum+3*t)-(2*t+P.length+t) := by
  dsimp only
  simp only [List.sum_replicate,List.length_replicate,smul_eq_mul,mul_one]
  omega

/-- An exact window containing arbitrarily near-critical grades has one
contracting and one expanding stage, rather than a same-sign alphabet. -/
theorem mixed_sign_grades (t H : ℕ) (ht : 0<t) (hH : 5*t<H)
    (hcap : 3*H≤20*t) :
    (3:ℕ)^(3*t)<2^(5*t) ∧ (2:ℕ)^(H-2*t)<3^(3*t) := by
  constructor
  · simpa only [pow_mul] using
      (Nat.pow_lt_pow_left (by norm_num : (3:ℕ)^3<2^5) ht.ne')
  · have hh : ((2:ℕ)^(H-2*t))^3<(3^(3*t))^3 := by
      calc
        ((2:ℕ)^(H-2*t))^3=2^(3*(H-2*t)) := by rw [←pow_mul];congr 1;omega
        _≤2^(14*t) := Nat.pow_le_pow_right (by decide) (by omega)
        _=((2:ℕ)^14)^t := by rw [pow_mul]
        _<((3:ℕ)^9)^t := Nat.pow_lt_pow_left (by norm_num) ht.ne'
        _=(3^(3*t))^3 := by rw [←pow_mul,←pow_mul];congr 1;omega
    by_contra hn
    have hh' := Nat.pow_le_pow_left (Nat.le_of_not_gt hn) 3
    omega

#print axioms mixed_sign_grades
#print axioms complementary_grades
#print axioms denominator_ne_one
end CollatzConjecture.TwoStagePrefixExclusion

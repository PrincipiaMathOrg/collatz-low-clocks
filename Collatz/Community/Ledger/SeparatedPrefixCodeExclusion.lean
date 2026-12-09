import Collatz.Community.Ledger.CommonPrefixWordExclusion

/-! A union of distinct codePrefix cylinders, rather than one common codePrefix.
The two equal-grade prefixes have centers 1 and 5/7. Their integer source
residues are separated even across the two cylinders. Existing tail budgets,
periodic-order, actual-root and word-uniqueness APIs retain their authors' credit.
GPT-6.1-Sol. No assertion about the complementary cycle words. -/
namespace CollatzConjecture.SeparatedPrefixCodeExclusion
set_option autoImplicit false

def tile (b : Bool) : List ℕ := if b then [2,2] else [1,3]

def center (b : Bool) : ℕ := if b then 7 else 5

def codePrefix : ℕ → Bool → List ℕ
  | 0, _ => []
  | m+1, b => codePrefix m b ++ tile b

@[simp] theorem prefix_length (m : ℕ) (b : Bool) :
    (codePrefix m b).length = 2*m := by
  induction m with
  | zero => rfl
  | succ m ih => cases b <;> simp [codePrefix,tile,ih] <;> omega

@[simp] theorem prefix_sum (m : ℕ) (b : Bool) :
    (codePrefix m b).sum = 4*m := by
  induction m with
  | zero => rfl
  | succ m ih => cases b <;> simp [codePrefix,tile,ih] <;> omega

theorem prefix_positive (m : ℕ) (b : Bool) : ∀ a∈codePrefix m b, 0<a := by
  induction m with
  | zero => simp [codePrefix]
  | succ m ih =>
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ih a ha
      · cases b <;> simp [tile] at ha <;> omega

theorem prefix_head (m : ℕ) (b : Bool) :
    (codePrefix (m+1) b).head?=some (if b then 2 else 1) := by
  induction m with
  | zero => cases b <;> simp [codePrefix,tile]
  | succ m ih =>
      change (codePrefix (m+1) b ++ tile b).head?=some (if b then 2 else 1)
      rw [List.head?_append,ih]
      rfl

/-- The two allowed prefixes disagree at the FIRST letter. -/
theorem distinct_prefix_heads (m : ℕ) :
    (codePrefix (m+1) true).head?≠(codePrefix (m+1) false).head? := by
  simp only [prefix_head,ite_true,Bool.false_eq_true,ite_false]
  decide

theorem prefix_center (m : ℕ) (b : Bool) :
    7*wordNumerator (codePrefix m b) + center b * 9^m = center b * 16^m := by
  induction m with
  | zero => simp [codePrefix,wordNumerator]
  | succ m ih =>
      have hpow : (2:ℕ)^(4*m) = 16^m := by norm_num [pow_mul]
      cases b <;>
        simp only [codePrefix,wordNumerator_append,prefix_sum,hpow,tile,center,
          Bool.false_eq_true,ite_false,ite_true,List.length_cons,List.length_nil,
          wordNumerator,pow_zero,pow_succ] at * <;> nlinarith

theorem prefix_numerator_le (m : ℕ) (b : Bool) :
    wordNumerator (codePrefix m b) ≤ 16^m := by
  have h := prefix_center m b
  have hc : center b ≤ 7 := by cases b <;> decide
  have hh : 7*wordNumerator (codePrefix m b) ≤ 7*16^m := by
    calc
      _ ≤ 7*wordNumerator (codePrefix m b)+center b*9^m := Nat.le_add_right _ _
      _ = center b*16^m := h
      _ ≤ 7*16^m := Nat.mul_le_mul_right _ hc
  omega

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

/-- The residue is derived from the actual codePrefix, with no spacing input. -/
theorem prefix_congruence (m : ℕ) (b : Bool) {x y : ℕ}
    (hw : AffineWord (codePrefix m b) x y) :
    (16:ℤ)^m ∣ 7*(x:ℤ)-(center b:ℤ) := by
  have hf := affineWord_formula hw
  have h2 : (2:ℕ)^(4*m) = 16^m := by norm_num [pow_mul]
  have h3 : (3:ℕ)^(2*m) = 9^m := by norm_num [pow_mul]
  simp only [prefix_sum,prefix_length,h2,h3] at hf
  have hc := prefix_center m b
  have hf' : (16:ℤ)^m*y = 9^m*x + wordNumerator (codePrefix m b) := by
    exact_mod_cast hf
  have hc' : 7*(wordNumerator (codePrefix m b):ℤ) + (center b:ℤ)*9^m =
      (center b:ℤ)*16^m := by exact_mod_cast hc
  have he : (16:ℤ)^m*(7*y-center b) = 9^m*(7*x-center b) := by
    nlinarith
  have hcop : IsCoprime ((16:ℤ)^m) (9^m) := by
    have hh : IsCoprime (16:ℤ) 9 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
    exact (hh.pow_left (m:=m)).pow_right (n:=m)
  apply hcop.dvd_of_dvd_mul_left
  exact ⟨7*(y:ℤ)-center b,he.symm⟩

/-- Distinct sources in EITHER cylinder are far apart. -/
theorem source_separation (m : ℕ) (b c : Bool) (x y : ℤ)
    (hx : (16:ℤ)^m ∣ 7*x-center b)
    (hy : (16:ℤ)^m ∣ 7*y-center c) (hxy : x<y) :
    (16:ℤ)^m-2 ≤ 7*(y-x) := by
  have hd : (16:ℤ)^m ∣ 7*(y-x)+(center b:ℤ)-center c := by
    convert hy.sub hx using 1; ring
  have hpos : 0 < 7*(y-x)+(center b:ℤ)-center c := by
    have hb : 5 ≤ center b ∧ center b ≤ 7 := by cases b <;> decide
    have hc : 5 ≤ center c ∧ center c ≤ 7 := by cases c <;> decide
    omega
  have hle := Int.le_of_dvd hpos hd
  have hb : (center b:ℤ) ≤ 7 := by cases b <;> decide
  have hc : (5:ℤ) ≤ center c := by cases c <;> decide
  omega

def block (m : ℕ) (c : Bool × List ℕ) : List ℕ := codePrefix m c.1 ++ c.2

theorem block_positive (m : ℕ) (c : Bool × List ℕ)
    (hc : ∀ a∈c.2,0<a) : ∀ a∈block m c,0<a := by
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · exact prefix_positive m c.1 a ha
  · exact hc a ha

@[simp] theorem block_length (m : ℕ) (c : Bool × List ℕ) (r : ℕ)
    (hl : c.2.length=r) : (block m c).length=2*m+r := by
  simp [block,hl]

@[simp] theorem block_sum (m : ℕ) (c : Bool × List ℕ) (R : ℕ)
    (hs : c.2.sum=R) : (block m c).sum=4*m+R := by
  simp [block,hs]

theorem block_numerator_bound (m r R : ℕ) (c : Bool × List ℕ)
    (hl : c.2.length=r) (hs : c.2.sum=R) (hp : ∀ a∈c.2,0<a)
    (hpay : 14*3^r ≤ 2^(4*m+r)) :
    7*wordNumerator (block m c) + 7*2^(4*m+R) ≤ 16^m*2^(4*m+R) := by
  have hR : r≤R := by
    have h := CommonPrefixCycleFamilies.length_le_sum hp
    simpa only [hl,hs] using h
  have h2 : (2:ℕ)^(4*m)=16^m := by norm_num [pow_mul]
  have hpow : (2:ℕ)^(R-r)*2^r=2^R := by rw [←pow_add,Nat.sub_add_cancel hR]
  have hbudget := CommonPrefixCycleFamilies.numerator_budget hp
  rw [hl,hs] at hbudget
  have hpre := prefix_numerator_le m c.1
  have hone : 1≤(2:ℕ)^(R-r) := by
    have hh : 0<(2:ℕ)^(R-r) := by positivity
    omega
  have hfull : wordNumerator (block m c)+2^(4*m+R) ≤
      2*16^m*2^(R-r)*3^r := by
    unfold block
    rw [wordNumerator_append,prefix_sum,hl,pow_add,h2]
    nlinarith [mul_le_mul_of_nonneg_left hbudget (Nat.zero_le ((16:ℕ)^m)),
      mul_le_mul_of_nonneg_left hpre (Nat.zero_le ((3:ℕ)^r)),
      mul_le_mul_of_nonneg_left hone (Nat.zero_le ((16:ℕ)^m*3^r))]
  have hpay' : 14*3^r ≤ 16^m*2^r := by simpa only [pow_add,h2] using hpay
  calc
    7*wordNumerator (block m c)+7*2^(4*m+R) =
        7*(wordNumerator (block m c)+2^(4*m+R)) := by ring
    _ ≤ 7*(2*16^m*2^(R-r)*3^r) := Nat.mul_le_mul_left 7 hfull
    _ = (16^m*2^(R-r))*(14*3^r) := by ring
    _ ≤ (16^m*2^(R-r))*(16^m*2^r) := Nat.mul_le_mul_left _ hpay'
    _ = 16^m*(16^m*(2^(R-r)*2^r)) := by ring
    _ = 16^m*(16^m*2^R) := by rw [hpow]
    _ = 16^m*2^(4*m+R) := by rw [pow_add,h2]

theorem block_source_congruence (m : ℕ) (c : Bool × List ℕ) {x z : ℕ}
    (hw : AffineWord (block m c) x z) :
    (16:ℤ)^m ∣ 7*(x:ℤ)-center c.1 := by
  obtain ⟨y,hy,_⟩ := split_affine hw
  exact prefix_congruence m c.1 hy

/-- The closing order argument for the union of distinct prefix cylinders. -/
theorem boundaries_constant (m r R n : ℕ) (hn : 0<n)
    (c : ℕ → Bool × List ℕ) (x : ℕ → ℕ)
    (hl : ∀ i,(c i).2.length=r) (hs : ∀ i,(c i).2.sum=R)
    (hp : ∀ i a,a∈(c i).2 → 0<a)
    (hpay : 14*3^r ≤ 2^(4*m+r))
    (hperiod : ∀ i,x (i+n)=x i)
    (hw : ∀ i,AffineWord (block m (c i)) (x i) (x (i+1))) :
    ∀ i j,x i=x j := by
  let A : ℤ := 3^(2*m+r)
  let B : ℤ := 2^(4*m+R)
  let g : ℤ := 16^m
  let b := fun i => (wordNumerator (block m (c i)):ℤ)
  have hA : 0<A := by dsimp [A];positivity
  have hB : 0<B := by dsimp [B];positivity
  have hrec (i : ℕ) : B*(x (i+1):ℤ)=A*(x i:ℤ)+b i := by
    have h := affineWord_formula (hw i)
    rw [block_sum m (c i) R (hs i),block_length m (c i) r (hl i)] at h
    dsimp [A,B,b]
    exact_mod_cast h
  have hb (i : ℕ) : 7*b i+7*B≤g*B := by
    dsimp [b,B,g]
    exact_mod_cast block_numerator_bound m r R (c i) (hl i) (hs i) (hp i) hpay
  have hc (i : ℕ) := block_source_congruence m (c i) (hw i)
  have horder : ∀ i j,(x i:ℤ)<x j → (x (i+1):ℤ)≤x (j+1) := by
    intro i j hij
    by_contra hrev
    have hout : (x (j+1):ℤ)<x (i+1) := by omega
    have hsep : g-2 ≤ 7*((x (i+1):ℤ)-x (j+1)) :=
      source_separation m (c (j+1)).1 (c (i+1)).1
        (x (j+1)) (x (i+1)) (hc (j+1)) (hc (i+1)) hout
    have hbi : 0≤b i := by dsimp [b];positivity
    have hbj : 0≤b j := by dsimp [b];positivity
    have hi := hrec i
    have hj := hrec j
    have hbu := hb i
    nlinarith [mul_le_mul_of_nonneg_left hsep hB.le,
      mul_nonneg hA.le (show 0≤(x j:ℤ)-x i by omega)]
  have he := CyclicLatticeCrossing.periodic_strict_order_constant n hn
    (fun i => (x i:ℤ)) (fun i => by exact_mod_cast hperiod i) horder
  intro i j
  exact_mod_cast he i j

theorem blocks_constant (m r R n : ℕ) (hn : 0<n)
    (c : ℕ → Bool × List ℕ) (x : ℕ → ℕ)
    (hl : ∀ i,(c i).2.length=r) (hs : ∀ i,(c i).2.sum=R)
    (hp : ∀ i a,a∈(c i).2 → 0<a)
    (hpay : 14*3^r ≤ 2^(4*m+r))
    (hperiod : ∀ i,x (i+n)=x i)
    (hw : ∀ i,AffineWord (block m (c i)) (x i) (x (i+1)))
    (hodd : Odd (x 0)) : ∀ i j,block m (c i)=block m (c j) := by
  have he := boundaries_constant m r R n hn c x hl hs hp hpay hperiod hw
  have hw' (i : ℕ) : AffineWord (block m (c i)) (x 0) (x 0) := by
    simpa only [he i 0,he (i+1) 0] using hw i
  intro i j
  exact FirstHitOddWords.positive_affineWord_unique_of_sum
    (hw' i) (hw' j) (block_positive m (c i) (hp i))
    (block_positive m (c j) (hp j)) hodd
    (by rw [block_sum m (c i) R (hs i),block_sum m (c j) R (hs j)])

def word (m : ℕ) (cs : List (Bool × List ℕ)) : List ℕ :=
  cs.flatMap (block m)

private def boundary (m : ℕ) (cs : List (Bool × List ℕ)) (i : ℕ) : ℕ :=
  cycleValue (word m (cs.drop i)++word m (cs.take i))

private theorem split_word (m : ℕ) (cs : List (Bool × List ℕ)) (i : ℕ) :
    word m cs=word m (cs.take i)++word m (cs.drop i) := by
  unfold word
  rw [←List.flatMap_append,List.take_append_drop]

private theorem endpoint_unique {u : List ℕ} {x y z : ℕ}
    (h : AffineWord u x y) (h' : AffineWord u x z) : y=z := by
  exact Nat.mul_left_cancel (by positivity : 0<(2:ℕ)^u.sum)
    ((affineWord_formula h).trans (affineWord_formula h').symm)

private theorem prefix_path (m : ℕ) (cs : List (Bool × List ℕ))
    (hd : 0<cycleDenominator (word m cs))
    (hi : (cycleRoot (word m cs)).den=1) (i : ℕ) :
    AffineWord (word m (cs.take i)) (cycleValue (word m cs)) (boundary m cs i) := by
  have hs := split_word m cs i
  have hd' : 0<cycleDenominator (word m (cs.take i)++word m (cs.drop i)) := by
    rw [←hs]
    exact hd
  have hi' : (cycleRoot (word m (cs.take i)++word m (cs.drop i))).den=1 := by
    rw [←hs]
    exact hi
  dsimp only [boundary]
  simpa only [←hs] using
    affineWord_prefix_of_integral_root (word m (cs.take i)) (word m (cs.drop i)) hd' hi'

private theorem boundary_step (m : ℕ) (cs : List (Bool × List ℕ))
    (hd : 0<cycleDenominator (word m cs))
    (hi : (cycleRoot (word m cs)).den=1) (i : ℕ) (hr : i<cs.length) :
    AffineWord (block m cs[i]) (boundary m cs i) (boundary m cs (i+1)) := by
  have htake : word m (cs.take (i+1))=word m (cs.take i)++block m cs[i] := by
    unfold word
    rw [List.take_succ_eq_append_getElem hr,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hh := prefix_path m cs hd hi (i+1)
  rw [htake] at hh
  obtain ⟨y,hy,hstep⟩ := split_affine hh
  have he : y=boundary m cs i := endpoint_unique hy (prefix_path m cs hd hi i)
  simpa only [he] using hstep

private theorem boundary_next_mod (m : ℕ) (cs : List (Bool × List ℕ))
    (r : ℕ) (hr : r<cs.length) :
    boundary m cs ((r+1)%cs.length)=boundary m cs (r+1) := by
  by_cases h : r+1=cs.length
  · rw [h,Nat.mod_self]
    simp [boundary,word]
  · rw [Nat.mod_eq_of_lt (by omega : r+1<cs.length)]

theorem word_positive (m : ℕ) (cs : List (Bool × List ℕ))
    (hp : ∀ c∈cs,∀ a∈c.2,0<a) : ∀ a∈word m cs,0<a := by
  intro a ha
  obtain ⟨c,hc,ha⟩ := List.mem_flatMap.mp ha
  exact block_positive m c (hp c hc) a ha

/-- Every mixed word over the full tail alphabet and BOTH prefix cylinders
has nonintegral root. All boundary states and the closing spacing estimate
are derived; the caller supplies no trajectory or common prefix. -/
theorem denominator_ne_one (m r R : ℕ) (cs : List (Bool × List ℕ))
    (hl : ∀ c∈cs,c.2.length=r) (hs : ∀ c∈cs,c.2.sum=R)
    (hp : ∀ c∈cs,∀ a∈c.2,0<a)
    (hpay : 14*3^r ≤ 2^(4*m+r))
    (i j : Fin cs.length) (hmix : block m (cs.get i)≠block m (cs.get j))
    (hd : 0<cycleDenominator (word m cs)) :
    (cycleRoot (word m cs)).den≠1 := by
  intro hi
  have hn : 0<cs.length := Nat.zero_lt_of_lt i.isLt
  let x := fun k => boundary m cs (k%cs.length)
  let choice := fun k => cs.get ⟨k%cs.length,Nat.mod_lt k hn⟩
  have hperiod : ∀ k,x (k+cs.length)=x k := by
    intro k
    dsimp only [x]
    rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
  have hw : ∀ k,AffineWord (block m (choice k)) (x k) (x (k+1)) := by
    intro k
    dsimp only [x,choice]
    have hnext : (k+1)%cs.length=(k%cs.length+1)%cs.length := by
      simp only [Nat.add_mod,Nat.mod_mod]
    rw [hnext,boundary_next_mod m cs (k%cs.length) (Nat.mod_lt k hn)]
    exact boundary_step m cs hd hi (k%cs.length) (Nat.mod_lt k hn)
  have hl' : ∀ k,(choice k).2.length=r := fun k => hl _ (List.get_mem _ _)
  have hs' : ∀ k,(choice k).2.sum=R := fun k => hs _ (List.get_mem _ _)
  have hp' : ∀ k a,a∈(choice k).2 → 0<a := fun k => hp _ (List.get_mem _ _)
  have hodd : Odd (x 0) := by
    have h := Nat.not_even_iff_odd.mp
      (cycleValue_not_even hd hi (word_positive m cs hp))
    simpa [x,boundary,word] using h
  have hc := blocks_constant m r R cs.length hn choice x hl' hs' hp'
    hpay hperiod hw hodd
  have hei : choice i.val=cs.get i := by
    dsimp only [choice]
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  have hej : choice j.val=cs.get j := by
    dsimp only [choice]
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt j.isLt
  exact hmix (by simpa only [hei,hej] using hc i.val j.val)

/-- An infinite parameter range with tail length larger than EITHER
prefix's total exponent, and tail excess larger than EITHER prefix length.
Thus the earlier natural-cut common-prefix buffers do not discharge it. -/
theorem complementary_grades (m R : ℕ) (hm : 4 ≤ m) (hR : 7*m+1 ≤ R) :
    14*3^(5*m)≤2^(4*m+5*m) ∧
    (∀ b, (codePrefix m b).sum<5*m ∧ (codePrefix m b).length<R-5*m) ∧
    2*m+5*m=7*m := by
  have hpow : ∀ k, 4 ≤ k → 14*(243:ℕ)^k≤512^k := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        calc
          14*(243:ℕ)^(k+1)=243*(14*243^k) := by rw [pow_succ];ring
          _≤243*512^k := Nat.mul_le_mul_left _ ih
          _≤512*512^k := Nat.mul_le_mul_right _ (by decide)
          _=512^(k+1) := by rw [pow_succ];ring
  constructor
  · have ht := hpow m hm
    simpa only [show 4*m+5*m=9*m by omega,pow_mul,
      show (3:ℕ)^5=243 by norm_num,show (2:ℕ)^9=512 by norm_num] using ht
  constructor
  · intro b
    simp only [prefix_sum,prefix_length]
    omega
  · omega

#print axioms prefix_congruence
#print axioms source_separation
#print axioms blocks_constant
#print axioms denominator_ne_one
#print axioms complementary_grades
end CollatzConjecture.SeparatedPrefixCodeExclusion

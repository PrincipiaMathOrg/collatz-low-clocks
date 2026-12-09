import Collatz.Community.Ledger.CyclicOffsetSpacing
import Collatz.Community.Ledger.PaddedThreeBlockCycles
import Collatz.Community.Ledger.PhysicalFirstHitTransfer
import Collatz.Ledger.CycleRealization

/-! The phase congruence is Joshua Alsalihi's spacing argument, already
formalized in CyclicOffsetSpacing. This extension uses a strict crossing
of one level in both directions. Application to an unbounded actual-word
alphabet is separate; no general Collatz claim. GPT-6.1-Sol. -/
namespace CollatzConjecture.CyclicLatticeCrossing
set_option autoImplicit false

theorem periodic_strict_order_constant (n : ℕ) (hn : 0<n) (x : ℕ → ℤ)
    (hperiod : ∀ i, x (i+n)=x i)
    (horder : ∀ i j, x i<x j → x (i+1)≤x (j+1)) :
    ∀ i j, x i=x j := by
  have hdown : ∀ i, x (i+1)≤x i := by
    intro i
    by_contra hh
    have hx : x i<x (i+1) := by omega
    have hstay : ∀ t, x (i+1)≤x (i+(t+1)) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
          simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using
            horder i (i+(t+1)) (hx.trans_le ih)
    have hh := hstay (n-1)
    have he : n-1+1=n := by omega
    rw [he,hperiod] at hh
    omega
  have hadj : ∀ i, x i=x (i+1) := by
    intro i
    have hm : Antitone (fun t => x (i+t)) := by
      apply antitone_nat_of_succ_le
      intro t
      simpa only [Nat.add_assoc] using hdown (i+t)
    have hh := hm (show 1≤n by omega)
    dsimp only at hh
    rw [hperiod] at hh
    exact le_antisymm hh (hdown i)
  have hz : ∀ i, x i=x 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (hadj i).symm.trans ih
  exact fun i j => (hz i).trans (hz j).symm

theorem strict_order_of_span (A B g lo hi : ℤ) (x b : ℕ → ℤ)
    (hA : 0<A) (hB : 0<B) (_hg : 0<g)
    (hrec : ∀ i, B*x (i+1)=A*x i+b i)
    (hb : ∀ i, lo≤b i ∧ b i≤hi)
    (hspan : hi-lo<g*(A+B))
    (hdiv : ∀ i j, g∣x i-x j) (i j : ℕ) (hx : x i<x j) :
    x (i+1)≤x (j+1) := by
  by_contra hh
  have hin : g≤x j-x i := Int.le_of_dvd (by omega) (hdiv j i)
  have hout : g≤x (i+1)-x (j+1) := Int.le_of_dvd (by omega) (hdiv _ _)
  have h1 := hrec i
  have h2 := hrec j
  have h3 := hb i
  have h4 := hb j
  nlinarith [mul_le_mul_of_nonneg_left hin hA.le,
    mul_le_mul_of_nonneg_left hout hB.le]

/-- Nonconstant periodic lattice trajectories require offset spread at least
g*(A+B), including in arbitrarily near-critical grades. -/
theorem constant_of_lattice_span (A B g lo hi : ℤ) (n : ℕ) (x b : ℕ → ℤ)
    (hn : 0<n) (hA : 0<A) (hB : 0<B) (hg : 0<g)
    (hperiod : ∀ i, x (i+n)=x i)
    (hrec : ∀ i, B*x (i+1)=A*x i+b i)
    (hb : ∀ i, lo≤b i ∧ b i≤hi)
    (hspan : hi-lo<g*(A+B))
    (hres : ∀ i j, g∣b i-b j)
    (hcop : IsCoprime g (B^n-A^n)) : ∀ i j, x i=x j := by
  apply periodic_strict_order_constant n hn x hperiod
  apply strict_order_of_span A B g lo hi x b hA hB hg hrec hb hspan
  exact CyclicOffsetSpacing.phase_difference_dvd A B g n x b hperiod hrec hres hcop

#print axioms constant_of_lattice_span
end CollatzConjecture.CyclicLatticeCrossing


/-! A common-prefix exclusion for unbounded equal-grade tail alphabets.
Uses Joshua Alsalihi's accepted phase congruence, the strict crossing
extension, and the existing positive-word uniqueness API. GPT-6.1-Sol.
No claim of literature priority or of general cycle exclusion. -/
namespace CollatzConjecture.CommonPrefixCycleFamilies
set_option autoImplicit false

theorem length_le_sum {u : List ℕ} (hu : ∀ a∈u,0<a) : u.length≤u.sum := by
  induction u with
  | nil => simp
  | cons a u ih =>
      have ha := hu a (by simp)
      have ht := ih (fun b hb => hu b (by simp [hb]))
      simp only [List.length_cons,List.sum_cons]
      omega

/-- The full positive-composition alphabet has a uniform numerator bracket. -/
theorem numerator_budget {u : List ℕ} (hu : ∀ a∈u,0<a) :
    wordNumerator u+2^u.sum≤2^(u.sum-u.length)*3^u.length := by
  induction u with
  | nil => simp [wordNumerator]
  | cons a u ih =>
      have ha : 0<a := hu a (by simp)
      have hu' : ∀ b∈u,0<b := fun b hb => hu b (by simp [hb])
      have ht := ih hu'
      have hlen := length_le_sum hu'
      have he : a+u.sum-(u.length+1)=(a-1)+(u.sum-u.length) := by omega
      have ha' : a=(a-1)+1 := by omega
      have hpow : (2:ℕ)^a=2*2^(a-1) := by
        nth_rw 1 [ha']
        rw [pow_succ]
        ring
      simp only [wordNumerator,List.sum_cons,List.length_cons,he,pow_add,pow_succ]
      rw [hpow]
      have hge : 1≤(2:ℕ)^(a-1)*2^(u.sum-u.length) := by
        have hh : 0<(2:ℕ)^(a-1)*2^(u.sum-u.length) := by positivity
        omega
      nlinarith [mul_le_mul_of_nonneg_right ht (Nat.zero_le ((2:ℕ)^(a-1))),
        mul_le_mul_of_nonneg_right hge (Nat.zero_le ((3:ℕ)^u.length))]

theorem numerator_lt {u : List ℕ} (hu : ∀ a∈u,0<a) :
    wordNumerator u<2^(u.sum-u.length)*3^u.length := by
  have ht := numerator_budget hu
  have hp : 0<(2:ℕ)^u.sum := by positivity
  omega

theorem boundaries_constant (P : List ℕ) (n r S : ℕ) (hn : 0<n) (hr : 0<r)
    (u : ℕ → List ℕ) (x : ℕ → ℕ)
    (hlen : ∀ i, (u i).length=r) (hsum : ∀ i, (u i).sum=S)
    (hpos : ∀ i a, a∈u i → 0<a) (hprefix : S-r≤P.length)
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
  have hpow : (2:ℕ)^(S-r)≤3^P.length := by
    calc
      (2:ℕ)^(S-r)≤3^(S-r) := Nat.pow_le_pow_left (by decide) _
      _≤3^P.length := Nat.pow_le_pow_right (by decide) hprefix
  have hWA : W≤A := by
    have hh : (2:ℤ)^(S-r)≤3^P.length := by exact_mod_cast hpow
    dsimp [W,A]
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hspan : lo+g*W-lo<g*(A+B) := by
    nlinarith [mul_le_mul_of_nonneg_left hWA hg.le,mul_pos hg hB]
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
    (hpos : ∀ i a, a∈u i → 0<a) (hprefix : S-r≤P.length)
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

/-- The condition covers every sufficiently large near-critical total grade,
with tail length growing as half the grade, not a fixed finite alphabet. -/
theorem every_grade_has_prefix (L K : ℕ) (hK : 4≤K) (hL : K+K/2≤L) :
    ∃ P : List ℕ, (∀ a∈P,0<a) ∧ 0<K/2 ∧
      2*(K/2)-K/2≤P.length ∧
      P.length+K/2=K ∧ P.sum+2*(K/2)=L := by
  refine ⟨List.replicate (K-K/2-1) 1++[L-K-K/2+1],?_,by omega,?_,?_,?_⟩
  · intro a ha
    simp only [List.mem_append,List.mem_replicate,List.mem_singleton] at ha
    rcases ha with ⟨_,rfl⟩|rfl <;> omega
  · simp only [List.length_append,List.length_replicate,List.length_singleton]
    omega
  · simp only [List.length_append,List.length_replicate,List.length_singleton]
    omega
  · simp only [List.sum_append,List.sum_replicate,List.sum_singleton,smul_eq_mul,mul_one]
    omega

#print axioms every_grade_has_prefix
#print axioms boundaries_constant
#print axioms tails_constant
end CollatzConjecture.CommonPrefixCycleFamilies


/-! Direct cycle-root consumer of the unbounded common-prefix tail family.
The finite periodic-boundary assembly reuses PaddedBlockWordExclusion's
argument; the arithmetic family proof is CommonPrefixCycleFamilies.
Original phase congruence: Joshua Alsalihi. Canonical root-prefix and
positive-word uniqueness authors retain credit. GPT-6.1-Sol. -/
namespace CollatzConjecture.CommonPrefixWordExclusion
set_option autoImplicit false

def word (P : List ℕ) (cs : List (List ℕ)) : List ℕ :=
  cs.flatMap (fun c => P++c)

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

theorem word_positive (P : List ℕ) (cs : List (List ℕ))
    (hP : ∀ a∈P,0<a) (hpos : ∀ u∈cs,∀ a∈u,0<a) :
    ∀ a∈word P cs,0<a := by
  intro a ha
  simp only [word,List.mem_flatMap,List.mem_append] at ha
  obtain ⟨u,hu,ha⟩ := ha
  rcases ha with ha|ha
  · exact hP a ha
  · exact hpos u hu a ha

/-- Every mixed finite word from the full equal-grade positive-tail alphabet
is nonintegral when the common prefix length dominates the tail excess.
No periodic trajectory or arithmetic closing estimate is supplied. -/
theorem denominator_ne_one (P : List ℕ) (cs : List (List ℕ)) (r S : ℕ)
    (hr : 0<r) (hP : ∀ a∈P,0<a)
    (hlen : ∀ u∈cs,u.length=r) (hsum : ∀ u∈cs,u.sum=S)
    (hpos : ∀ u∈cs,∀ a∈u,0<a) (hprefix : S-r≤P.length)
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
  have hc := CommonPrefixCycleFamilies.tails_constant P cs.length r S hn hr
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
end CollatzConjecture.CommonPrefixWordExclusion

import Collatz.Community.Ledger.SuccessorFrontier
import Collatz.Ledger.CycleSuffix

/-!
# An all-period paired-order obstruction for unequal half-turn defects

For W=A B A[p] B[q], where only the last letters are raised and 0<p<q,
actual positive integral nontrivial words must have z<t at the four boundary
states x --A--> z --B--> y --A[p]--> t --B[q]--> x.

This formalizes the paired-order argument of Armstrong et al., pinned at
https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/half-defect-positive-order-exclusion/README.md
The final contradiction uses Principia's already accepted successor sum ratio.
It supplies no full half-turn exclusion and no assertion about arbitrary
many-mismatch rotations. No external gap estimate is assumed.
-/

namespace CollatzConjecture.UnbalancedHalfTurnOrder

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem paired_quotients
    {P R Q S k l x z y t C D : ℕ}
    (hP : 0 < P) (hS : 0 < S) (hQ : 0 < Q) (hR : 0 < R)
    (hl : 1 ≤ l) (hzt : t < z)
    (hQP : Q.Coprime P) (hSR : S.Coprime R)
    (hA : Q*z = P*x+C) (hB : S*y = R*z+D)
    (hAp : Q*(k*t) = P*y+C) (hBq : S*(l*x) = R*t+D) :
    ∃ H J : ℕ, 0 < H ∧ 0 < J ∧
      y = x+Q*H ∧ z = t+S*J ∧ k*t = z+P*H ∧ y = l*x+R*J := by
  have hly : l*x < y := by nlinarith
  have hxy : x < y := lt_of_le_of_lt (Nat.le_mul_of_pos_left x (by omega)) hly
  have hzkt : z < k*t := by nlinarith
  have hdA : Q*(k*t-z) = P*(y-x) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    omega
  have hdivA : Q ∣ y-x := hQP.dvd_of_dvd_mul_left ⟨k*t-z,hdA.symm⟩
  obtain ⟨H,hH⟩ := hdivA
  have hy : y = x+Q*H := by omega
  have hHpos : 0 < H := by
    by_contra! h
    have h0 : H=0 := by omega
    simp only [h0,mul_zero,add_zero] at hy
    omega
  have hz : k*t = z+P*H := by nlinarith
  have hdB : S*(y-l*x) = R*(z-t) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    omega
  have hdivB : S ∣ z-t := hSR.dvd_of_dvd_mul_left ⟨y-l*x,hdB.symm⟩
  obtain ⟨J,hJ⟩ := hdivB
  have hzt' : z = t+S*J := by omega
  have hJpos : 0 < J := by
    by_contra! h
    have h0 : J=0 := by omega
    simp only [h0,mul_zero,add_zero] at hzt'
    omega
  have hy' : y = l*x+R*J := by nlinarith
  exact ⟨H,J,hHpos,hJpos,hy,hzt',hz,hy'⟩

private theorem retained_bounds
    {P R Q S k l c H J x z : ℝ}
    (hP : 0<P) (hR : 0<R) (hQ : 0<Q) (hS : 0<S)
    (hk : 1<k) (hl : 2*k≤l) (hH : 1≤H) (hJ : 1≤J)
    (hA : Q*z=P*x+c)
    (hz : (k-1)*z=P*H+k*S*J)
    (hx : (l-1)*x=Q*H-R*J)
    {v : ℝ} (hv : 0<v) (hbound : v*c<P*Q) :
    v < 2*k ∧ v*S < P := by
  have hl1 : 0<l-1 := by linarith
  have hk1 : 0<k-1 := by linarith
  have hgap : 0<l-k := by linarith
  have hi : (k-1)*(l-1)*c =
      (k*Q*S*(l-1)+P*R*(k-1))*J+P*Q*(l-k)*H := by
    linear_combination Q*(l-1)*hz-P*(k-1)*hx-(k-1)*(l-1)*hA
  have hfirst : P*Q*(l-k) < (k-1)*(l-1)*c := by
    have h1 := mul_le_mul_of_nonneg_left hH
      (show 0≤P*Q*(l-k) by positivity)
    have h2 : 0 < (k*Q*S*(l-1)+P*R*(k-1))*J := by positivity
    linarith only [hi,h1,h2]
  have hb := mul_lt_mul_of_pos_left hbound (mul_pos hk1 hl1)
  have hf := mul_lt_mul_of_pos_left hfirst hv
  have he : v*(l-k) < (k-1)*(l-1) := by
    apply (mul_lt_mul_iff_of_pos_right (mul_pos hP hQ)).mp
    calc
      _ = v*(P*Q*(l-k)) := by ring
      _ < v*((k-1)*(l-1)*c) := hf
      _ = ((k-1)*(l-1))*(v*c) := by ring
      _ < ((k-1)*(l-1))*(P*Q) := hb
  have hpoly : (k-1)*(l-1) < 2*k*(l-k) := by nlinarith
  have hvk : v < 2*k := by
    apply (mul_lt_mul_iff_of_pos_right hgap).mp
    exact he.trans hpoly
  have hsecond : k*Q*S*(l-1) < (k-1)*(l-1)*c := by
    have h1 := mul_le_mul_of_nonneg_left hJ
      (show 0≤k*Q*S*(l-1) by positivity)
    have h2 : 0 < P*R*(k-1)*J+P*Q*(l-k)*H := by positivity
    nlinarith only [hi,h1,h2]
  have hs : k*Q*S < (k-1)*c := by
    apply (mul_lt_mul_iff_of_pos_right hl1).mp
    nlinarith only [hsecond]
  have hsb := mul_lt_mul_of_pos_left hbound hk1
  have hsv := mul_lt_mul_of_pos_left hs hv
  have hvs : v*S*k < P*(k-1) := by
    apply (mul_lt_mul_iff_of_pos_right hQ).mp
    calc
      _ = v*(k*Q*S) := by ring
      _ < v*((k-1)*c) := hsv
      _ = (k-1)*(v*c) := by ring
      _ < (k-1)*(P*Q) := hsb
      _ = _ := by ring
  have hpk : P*(k-1)<P*k := by nlinarith
  have hfinal := hvs.trans hpk
  exact ⟨hvk,(mul_lt_mul_iff_of_pos_right (by linarith : 0<k)).mp hfinal⟩


private theorem split_path {u v : List ℕ} {x z : ℕ}
    (h : AffineWord (u++v) x z) : ∃ y, AffineWord u x y ∧ AffineWord v y z := by
  induction u generalizing x with
  | nil => exact ⟨x,.nil _,h⟩
  | cons a u ih =>
    cases h with
    | cons he ht =>
      obtain ⟨y,hy,hz⟩ := ih ht
      exact ⟨y,.cons he hy,hz⟩

private theorem positive_length_sum (w : List ℕ) (hw : ∀ a∈w,0<a) :
    w.length≤w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (by simp)
    have ht := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons,List.sum_cons]
    omega

private theorem numerator_scaled_lt (w : List ℕ) (hw : ∀ a∈w,0<a) :
    2^w.length * wordNumerator w < 3^w.length * 2^w.sum := by
  have h := Nat.mul_lt_mul_of_pos_left (wordNumerator_lt_pow_excess w hw)
    (by positivity : 0<(2:ℕ)^w.length)
  calc
    _ < 2^w.length*(2^(w.sum-w.length)*3^w.length) := h
    _ = 2^(w.length+(w.sum-w.length))*3^w.length := by rw [pow_add]; ring
    _ = _ := by rw [Nat.add_sub_of_le (positive_length_sum w hw)]; ring

private theorem not_even_start {w : List ℕ} {x y : ℕ}
    (h : AffineWord w x y) (hw : w≠[]) (hp : ∀ a∈w,0<a) : ¬Even x := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
    cases h with
    | cons he ht =>
      have ha := hp a (by simp)
      have htwo : 2 ∣ (2:ℕ)^a := dvd_pow_self _ ha.ne'
      have hd : 2 ∣ 3*x+1 := he ▸ dvd_mul_of_dvd_left htwo _
      rintro ⟨r,hr⟩
      obtain ⟨j,hj⟩ := hd
      omega

/-- A double-increase half-turn word. Only the last letter of each repeated
block is changed. -/
def word (U V : List ℕ) (a b p q : ℕ) : List ℕ :=
  ((U++[a])++(V++[b]))++((U++[a+p])++(V++[b+q]))

private theorem wrong_order_impossible
    (U V : List ℕ) (a b p q x z y t : ℕ)
    (hU : ∀ c∈U,0<c) (hV : ∀ c∈V,0<c) (ha : 0<a) (hb : 0<b)
    (hp : 0<p) (hpq : p<q)
    (hA : AffineWord (U++[a]) x z)
    (hB : AffineWord (V++[b]) z y)
    (hAp : AffineWord (U++[a+p]) y t)
    (hBq : AffineWord (V++[b+q]) t x)
    (hd : 0<cycleDenominator (word U V a b p q))
    (hi : (cycleRoot (word U V a b p q)).den=1)
    (hne : cycleRoot (word U V a b p q)≠1) (hzt : t<z) : False := by
  let A := U++[a]
  let B := V++[b]
  let al := A.length
  let bl := B.length
  let sa := A.sum
  let sb := B.sum
  let P := (3:ℕ)^al
  let R := (3:ℕ)^bl
  let Q := (2:ℕ)^sa
  let S := (2:ℕ)^sb
  let k := (2:ℕ)^p
  let l := (2:ℕ)^q
  let C := wordNumerator A
  let D := wordNumerator B
  have hApos : ∀ c∈A,0<c := by
    intro c hc
    simp only [A,List.mem_append,List.mem_singleton] at hc
    rcases hc with hc|rfl
    · exact hU c hc
    · exact ha
  have hBpos : ∀ c∈B,0<c := by
    intro c hc
    simp only [B,List.mem_append,List.mem_singleton] at hc
    rcases hc with hc|rfl
    · exact hV c hc
    · exact hb
  have hal : 0<al := by simp [al,A]
  have hbl : 0<bl := by simp [bl,B]
  have hasa : al ≤ sa := positive_length_sum A hApos
  have hbsb : bl ≤ sb := positive_length_sum B hBpos
  have hP : 0<P := by dsimp [P]; positivity
  have hR : 0<R := by dsimp [R]; positivity
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hS : 0<S := by dsimp [S]; positivity
  have hk : 1<k := by dsimp [k]; exact Nat.one_lt_two_pow hp.ne'
  have hkl : 2*k≤l := by
    dsimp [k,l]
    calc
      _ = 2^(p+1) := by rw [pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hAA : Q*z=P*x+C := affineWord_formula hA
  have hBB : S*y=R*z+D := affineWord_formula hB
  have hCC : Q*(k*t)=P*y+C := by
    have h := affineWord_formula hAp
    simpa [Q,P,C,k,al,sa,A,List.sum_append,List.length_append,
      wordNumerator_append,wordNumerator,pow_add,Nat.mul_assoc,Nat.add_assoc] using h
  have hDD : S*(l*x)=R*t+D := by
    have h := affineWord_formula hBq
    simpa [S,R,D,l,bl,sb,B,List.sum_append,List.length_append,
      wordNumerator_append,wordNumerator,pow_add,Nat.mul_assoc,Nat.add_assoc] using h
  obtain ⟨H,J,hH,hJ,hy,hz,hkt,hyl⟩ := paired_quotients hP hS hQ hR
    (by omega : 1≤l) hzt
    ((by decide : Nat.Coprime 2 3).pow sa al)
    ((by decide : Nat.Coprime 2 3).pow sb bl) hAA hBB hCC hDD
  have hz' : ((k:ℝ)-1)*z=(P:ℝ)*H+(k:ℝ)*S*J := by
    have h1 : (k:ℝ)*t=z+(P:ℝ)*H := by exact_mod_cast hkt
    have h2 : (z:ℝ)=t+(S:ℝ)*J := by exact_mod_cast hz
    nlinarith only [h1,h2]
  have hx' : ((l:ℝ)-1)*x=(Q:ℝ)*H-(R:ℝ)*J := by
    have h1 : (y:ℝ)=x+(Q:ℝ)*H := by exact_mod_cast hy
    have h2 : (y:ℝ)=(l:ℝ)*x+(R:ℝ)*J := by exact_mod_cast hyl
    linarith only [h1,h2]
  have hsbound := numerator_scaled_lt A hApos
  have hsbound' : ((2^al:ℕ):ℝ)*C<(P:ℝ)*Q := by exact_mod_cast hsbound
  have hret := retained_bounds (by exact_mod_cast hP) (by exact_mod_cast hR)
    (by exact_mod_cast hQ) (by exact_mod_cast hS)
    (by exact_mod_cast hk) (by exact_mod_cast hkl)
    (by exact_mod_cast hH : (1:ℝ)≤H) (by exact_mod_cast hJ : (1:ℝ)≤J)
    (by exact_mod_cast hAA) hz' hx' (by positivity) hsbound'
  have hsmall : (2:ℕ)^al < 2*k := by exact_mod_cast hret.1
  have halp : al≤p := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (n:=2) (by decide) (show p+1≤al by omega)
    rw [pow_succ'] at hpow
    change 2*2^p≤2^al at hpow
    change 2^al<2*2^p at hsmall
    omega
  have hlarge : (2:ℕ)^al*S<P := by exact_mod_cast hret.2
  have hN : (2:ℕ)^(al+bl)<3^al := by
    calc
      _ = 2^al*2^bl := by rw [pow_add]
      _ ≤ 2^al*S := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hbsb)
      _ < _ := hlarge
  have h8 : (3:ℕ)^(5*al)<2^(8*al) := by
    have h := Nat.pow_lt_pow_left (by decide : (3:ℕ)^5<2^8) hal.ne'
    simpa only [←pow_mul] using h
  have h5 : (2:ℕ)^(5*(al+bl))<(3:ℕ)^(5*al) := by
    have h := Nat.pow_lt_pow_left hN (by decide : (5:ℕ)≠0)
    simpa only [←pow_mul,Nat.mul_comm _ 5] using h
  have hlinear : 5*(al+bl)<8*al := by
    by_contra! h
    have he := Nat.pow_le_pow_right (n:=2) (by decide) h
    exact not_lt_of_ge he (h5.trans h8)
  have hpos : ∀ c∈word U V a b p q,0<c := by simp [word]; grind
  have hratio := SuccessorPacking.nontrivial_sum_ratio _ hpos hd hi hne
  have hlen : (word U V a b p q).length=2*(al+bl) := by
    simp [word,al,bl,A,B]; omega
  have hsum : (word U V a b p q).sum=2*(sa+sb)+p+q := by
    simp [word,sa,sb,A,B]; omega
  rw [hlen,hsum] at hratio
  omega

/-- The order branch with the smaller first defect and the larger first B-state
is impossible for every positive integral nontrivial word of this shape.
The remaining unequal-defect branch is not excluded by this theorem. -/
theorem actual_boundary_order
    (U V : List ℕ) (a b p q : ℕ)
    (hU : ∀ c∈U,0<c) (hV : ∀ c∈V,0<c) (ha : 0<a) (hb : 0<b)
    (hp : 0<p) (hpq : p<q)
    (hd : 0<cycleDenominator (word U V a b p q))
    (hi : (cycleRoot (word U V a b p q)).den=1)
    (hne : cycleRoot (word U V a b p q)≠1) :
    ∃ z y t : ℕ,
      AffineWord (U++[a]) (cycleValue (word U V a b p q)) z ∧
      AffineWord (V++[b]) z y ∧
      AffineWord (U++[a+p]) y t ∧
      AffineWord (V++[b+q]) t (cycleValue (word U V a b p q)) ∧ z<t := by
  let x := cycleValue (word U V a b p q)
  have hc := affineWord_of_integral_root hd hi
  change AffineWord (((U++[a])++(V++[b]))++((U++[a+p])++(V++[b+q]))) x x at hc
  obtain ⟨y,hAB,hApBq⟩ := split_path hc
  obtain ⟨z,hA,hB⟩ := split_path hAB
  obtain ⟨t,hAp,hBq⟩ := split_path hApBq
  refine ⟨z,y,t,hA,hB,hAp,hBq,?_⟩
  by_contra! h
  rcases lt_or_eq_of_le h with hlt|heq
  · exact wrong_order_impossible U V a b p q x z y t hU hV ha hb hp hpq
      hA hB hAp hBq hd hi hne hlt
  · have hBB := affineWord_formula hB
    have hBq' := affineWord_formula hBq
    rw [heq] at hBq'
    have hy : y=2^q*x := by
      simp only [List.sum_append,List.sum_singleton,List.length_append,
        List.length_singleton,wordNumerator_append,wordNumerator,pow_add,
        Nat.mul_assoc] at hBB hBq'
      nlinarith [show 0<(2:ℕ)^V.sum*2^b by positivity]
    have htwo : 2 ∣ (2:ℕ)^q := dvd_pow_self _ (by omega)
    have heven : Even y := by
      rw [even_iff_two_dvd,hy]
      exact dvd_mul_of_dvd_left htwo _
    exact not_even_start hAp (by simp) (by simp; grind) heven

end CollatzConjecture.UnbalancedHalfTurnOrder

#print axioms CollatzConjecture.UnbalancedHalfTurnOrder.actual_boundary_order
